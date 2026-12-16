class_name QuantumLattice
extends RefCounted

## Faithful pure-integer port of BatchRenderer's QuantumLattice.java
## (CRAM-QLattice v7/v9 2-int / 8-byte QNeuron packed layout).
##
## Level 1 of the Nested CA Model: 50,000 QNeurons partitioned as:
##   - [0 .. 41,999]     : 42,000 Hydration-shell water QNeurons
##   - [42,000 .. 43,999]:  2,000 Mitochondrial bioenergetic QNeurons
##   - [44,000 .. 44,999]:  1,000 80S Ribosome extrusion QNeurons
##   - [45,000 .. 45,999]:  1,000 26S Proteasome degradation QNeurons
##   - [46,000 .. 48,499]:  2,500 Protein-residue & FiberBrain QNeurons
##   - [48,500 .. 49,999]:  1,500 GroEL/GroES Chaperone allosteric QNeurons
##
## Packed 8-byte (2 x int32) record per neuron in `neuron_words`:
##   w0: bits 0..7   = ampX [-127..127]
##       bits 8..15  = ampY [-127..127]
##       bits 16..31 = phaseAmp [-16000..16000]
##   w1: bits 0..9   = confidence [0..1023]
##       bits 10..14 = tunnelAcc [0..31]
##       bits 15..17 = flags (FLAG_HALF_STEP=1, FLAG_TUNNELED=2, FLAG_INITIALIZED=4)
##       bits 18..21 = bias [-8..7]
##       bits 22..24 = fw0 [-4..3]
##       bits 25..27 = fw1 [-4..3]
##       bits 28..31 = wormholeDir [0..15]

const MAGIC := 0x0000003254414C51 # "QLAT2\0\0\0"
const VERSION := 2
const HEADER_BYTES := 4096
const NEURON_INTS := 2
const NEURON_BYTES := 8

const TOTAL_QNEURONS := 50000
const HYDRATION_COUNT := 42000
const MITO_BASE := 42000
const MITO_COUNT := 2000
const RIBO_BASE := 44000
const RIBO_COUNT := 1000
const PROT_BASE := 45000
const PROT_COUNT := 1000
const PROTEIN_BASE := 46000
const PROTEIN_COUNT := 2500
const CHAPERONE_BASE := 48500
const CHAPERONE_COUNT := 1500

const FLAG_HALF_STEP := 0x01
const FLAG_TUNNELED := 0x02
const FLAG_INITIALIZED := 0x04

const PHASE_CLAMP := 16000
const GOLDEN64 := -7046029254386353131 # 0x9E3779B97F4A7C15 as signed int64

# Pure-integer Boltzmann LUT: INT_EXP[d] ~= 256 * exp(-d / 8) for d = 0..63
const INT_EXP: Array[int] = [
	256, 226, 199, 176, 155, 137, 121, 107,
	 94,  83,  73,  65,  57,  50,  44,  39,
	 35,  31,  27,  24,  21,  19,  16,  14,
	 13,  11,  10,   9,   8,   7,   6,   5,
	  5,   4,   4,   3,   3,   2,   2,   2,
	  2,   2,   1,   1,   1,   1,   1,   1,
	  1,   1,   1,   1,   1,   1,   1,   1,
	  1,   1,   1,   1,   1,   1,   1,   1
]

static var TANH64_LUT: PackedInt32Array
static var _lut_ready := false

var neuron_words: PackedInt32Array
var neuron_count: int
var seed: int

var cram_temp: int = 64
var cram_beta_div: int = 4

var total_updates: int = 0
var total_tunnels: int = 0
var last_half_step_count: int = 0
var last_avg_confidence: int = 512
var last_mean_energy: int = 0
var step_count: int = 0
var wave_cursor: int = 0

static func _ensure_luts() -> void:
	if _lut_ready:
		return
	TANH64_LUT = PackedInt32Array()
	TANH64_LUT.resize(512)
	for i in range(512):
		@warning_ignore("integer_division")
		var y := (128 * i) / (i + 64)
		if y > 127:
			y = 127
		TANH64_LUT[i] = y
	_lut_ready = true

# Explicit signed bit-width helpers (GDScript `int` is 64-bit, unlike Java 32-bit `int`)
static func s8(v: int) -> int:
	var m := v & 0xFF
	return m - 256 if m >= 128 else m

static func s16(v: int) -> int:
	var m := v & 0xFFFF
	return m - 65536 if m >= 32768 else m

static func s4(v: int) -> int:
	var m := v & 0xF
	return m - 16 if m >= 8 else m

static func s3(v: int) -> int:
	var m := v & 0x7
	return m - 8 if m >= 4 else m

static func ushr64(x: int, shift: int) -> int:
	if shift <= 0:
		return x
	return ((x >> 1) & 0x7FFFFFFFFFFFFFFF) >> (shift - 1)

static func splitmix64(x: int) -> int:
	x = x + GOLDEN64
	x = (x ^ ushr64(x, 30)) * -4658895280553007687 # 0xBF58476D1CE4E5B9
	x = (x ^ ushr64(x, 27)) * -7723592293110705685 # 0x94D049BB133111EB
	return x ^ ushr64(x, 31)

static func clamp_int(v: int, lo: int, hi: int) -> int:
	return lo if v < lo else (hi if v > hi else v)

static func int_tanh_128(x: int, temp: int) -> int:
	_ensure_luts()
	if temp == 64:
		var ax := -x if x < 0 else x
		var y := TANH64_LUT[ax] if ax < 512 else 127
		return y if x >= 0 else -y
	var t := 1 if temp < 1 else temp
	var ax2 := -x if x < 0 else x
	@warning_ignore("integer_division")
	var y2 := (128 * ax2) / (ax2 + t)
	if y2 > 128:
		y2 = 128
	return y2 if x >= 0 else -y2

static func int_tanh64_fast(x: int) -> int:
	_ensure_luts()
	var ax := -x if x < 0 else x
	var y := TANH64_LUT[ax] if ax < 512 else 127
	return y if x >= 0 else -y

static func boltzmann_exp(d: int) -> int:
	if d <= 0:
		return 256
	return INT_EXP[d] if d < 64 else 1

## Pure-integer Rule-110 32-cell elementary cellular automaton step
static func rule110_step32(s: int) -> int:
	var s32 := s & 0xFFFFFFFF
	var left := ((s32 >> 1) | ((s32 & 1) << 31)) & 0xFFFFFFFF
	var right := (((s32 << 1) & 0xFFFFFFFF) | ((s32 >> 31) & 1)) & 0xFFFFFFFF
	return ((s32 ^ right) | ((~left & 0xFFFFFFFF) & s32 & right)) & 0xFFFFFFFF

static func bipolar_relu(x: int, shift: int) -> int:
	return (x >> shift) if x > 0 else 0

static func int_gaussian_step(h: int, scale: int) -> int:
	var s := s8(h) + s8(ushr64(h, 8)) + s8(ushr64(h, 16)) + s8(ushr64(h, 24))
	return (s * scale) >> 8

func _init(count: int = TOTAL_QNEURONS, seed_val: int = 133742) -> void:
	_ensure_luts()
	neuron_count = maxi(1, count)
	seed = seed_val
	neuron_words = PackedInt32Array()
	neuron_words.resize(neuron_count * NEURON_INTS)
	initialize_lattice(seed_val)

func initialize_lattice(seed_val: int) -> void:
	seed = seed_val
	for q in range(neuron_count):
		var s1 := splitmix64(seed_val ^ (q * GOLDEN64))
		var s2 := splitmix64(s1)

		var init_amp_x := int((ushr64(s2, 32) & 31)) - 16
		var init_amp_y := int((ushr64(s2, 40) & 31)) - 16
		var phase_amp := 0

		var fw0 := int(s1 & 7) - 3
		if fw0 == 0:
			fw0 = 1
		var fw1 := int(ushr64(s1, 4) & 7) - 3
		if fw1 == 0:
			fw1 = -1
		var bias := int(ushr64(s1, 8) & 7) - 3
		var wormhole_dir := int(ushr64(s1, 12) & 0xF)

		var w0 := (init_amp_x & 0xFF) | ((init_amp_y & 0xFF) << 8) | ((phase_amp & 0xFFFF) << 16)
		var w1 := 512 \
			| (FLAG_INITIALIZED << 15) \
			| ((bias & 0xF) << 18) \
			| ((fw0 & 0x7) << 22) \
			| ((fw1 & 0x7) << 25) \
			| ((wormhole_dir & 0xF) << 28)

		var off := q * NEURON_INTS
		neuron_words[off] = w0
		neuron_words[off + 1] = w1

	total_updates = 0
	total_tunnels = 0
	last_half_step_count = 0
	last_avg_confidence = 512
	last_mean_energy = 0
	step_count = 0
	wave_cursor = 0

static func set_neuron_genes(words: PackedInt32Array, off: int, phase_amp: int, bias: int, fw0: int, fw1: int) -> void:
	var cp := clamp_int(phase_amp, -PHASE_CLAMP, PHASE_CLAMP)
	var cb := clamp_int(bias, -8, 7)
	var cf0 := clamp_int(fw0, -4, 3)
	var cf1 := clamp_int(fw1, -4, 3)
	words[off] = (cp & 0xFFFF) << 16
	var w1 := (words[off + 1] & 0xF0000000) \
		| 512 \
		| (FLAG_INITIALIZED << 15) \
		| ((cb & 0xF) << 18) \
		| ((cf0 & 0x7) << 22) \
		| ((cf1 & 0x7) << 25)
	words[off + 1] = w1

static func reset_neuron_state(words: PackedInt32Array, off: int) -> void:
	words[off] = words[off] & 0xFFFF0000
	words[off + 1] = (words[off + 1] & 0xFFFC0000) | 512 | (FLAG_INITIALIZED << 15)

func reset_slice_state(start: int, count: int) -> void:
	for i in range(start, mini(neuron_count, start + count)):
		reset_neuron_state(neuron_words, i * NEURON_INTS)

static func step_neuron_in_place(
	words: PackedInt32Array, off: int,
	fiber_amp_x: int, fiber_amp_y: int,
	sensor_x: int, sensor_y: int,
	reward: int, temp: int
) -> int:
	var w0 := words[off]
	var w1 := words[off + 1]

	var old_amp_x := s8(w0)
	var old_amp_y := s8(w0 >> 8)
	var phase_amp := s16(w0 >> 16)

	var tunnel_acc := (w1 >> 10) & 0x1F
	var bias := s4(w1 >> 18)
	var fw0 := s3(w1 >> 22)
	var fw1 := s3(w1 >> 25)
	var meta_top := w1 & 0xFFFC0000

	var field_x := sensor_x + ((fw0 * fiber_amp_x) >> 3) + bias + (phase_amp >> 9)
	var field_y := sensor_y + ((fw1 * fiber_amp_y) >> 3) - (bias >> 1)

	var cand_x := int_tanh64_fast(field_x) if temp == 64 else int_tanh_128(field_x, temp)
	var cand_y := int_tanh64_fast(field_y) if temp == 64 else int_tanh_128(field_y, temp)
	var new_amp_x := (old_amp_x * 3 + cand_x) >> 2
	var new_amp_y := (old_amp_y * 3 + cand_y) >> 2

	var mag := (-field_x if field_x < 0 else field_x) + (-field_y if field_y < 0 else field_y)
	var half_step := 1 if mag <= 12 else 0
	var conf := (mag * 42) if half_step != 0 else mini(1023, 512 + ((mag - 12) << 2))

	var tunneled := 0
	if half_step != 0 or reward < 0:
		tunnel_acc += 4 if reward < 0 else 1
		if tunnel_acc >= 16:
			tunnel_acc = 0
			tunneled = 1
			var dir_sign := 1 if (w1 & 0x10000000) == 0 else -1
			new_amp_y = clamp_int(dir_sign * 96 + (new_amp_y >> 1), -127, 127)
			new_amp_x = clamp_int(new_amp_x + (32 if sensor_x >= 0 else -32), -127, 127)
	elif tunnel_acc > 0:
		tunnel_acc -= 1

	if reward != 0:
		phase_amp = clamp_int(phase_amp + (reward << 4), -PHASE_CLAMP, PHASE_CLAMP)

	var flags := FLAG_INITIALIZED | half_step | (tunneled << 1)
	words[off] = (new_amp_x & 0xFF) | ((new_amp_y & 0xFF) << 8) | ((phase_amp & 0xFFFF) << 16)
	words[off + 1] = (conf & 0x3FF) | ((tunnel_acc & 0x1F) << 10) | (flags << 15) | meta_top
	return flags

static func step_neuron_direct(
	words: PackedInt32Array, off: int,
	field_x: int, field_y: int,
	reward: int, temp: int, damp: bool
) -> int:
	var w0 := words[off]
	var w1 := words[off + 1]

	var old_amp_x := s8(w0)
	var old_amp_y := s8(w0 >> 8)
	var phase_amp := s16(w0 >> 16)
	var tunnel_acc := (w1 >> 10) & 0x1F
	var meta_top := w1 & 0xFFFC0000

	var cand_x := int_tanh64_fast(field_x) if temp == 64 else int_tanh_128(field_x, temp)
	var cand_y := int_tanh64_fast(field_y) if temp == 64 else int_tanh_128(field_y, temp)
	var new_amp_x := ((old_amp_x * 3 + cand_x) >> 2) if damp else cand_x
	var new_amp_y := ((old_amp_y * 3 + cand_y) >> 2) if damp else cand_y

	var mag := (-field_x if field_x < 0 else field_x) + (-field_y if field_y < 0 else field_y)
	var half_step := 1 if mag <= 12 else 0
	var conf := (mag * 42) if half_step != 0 else mini(1023, 512 + ((mag - 12) << 2))

	var tunneled := 0
	if reward < 0:
		tunnel_acc += 4
		if tunnel_acc >= 16:
			tunnel_acc = 0
			tunneled = 1
			var dir_sign := 1 if (w1 & 0x10000000) == 0 else -1
			new_amp_y = clamp_int(dir_sign * 96 + (new_amp_y >> 1), -127, 127)
			new_amp_x = clamp_int(new_amp_x + (32 if field_x >= 0 else -32), -127, 127)
	elif tunnel_acc > 0:
		tunnel_acc -= 1

	if reward != 0:
		var sign := 1 if new_amp_x >= 0 else -1
		phase_amp = clamp_int(phase_amp + sign * (reward << 4), -PHASE_CLAMP, PHASE_CLAMP)

	var flags := FLAG_INITIALIZED | half_step | (tunneled << 1)
	words[off] = (new_amp_x & 0xFF) | ((new_amp_y & 0xFF) << 8) | ((phase_amp & 0xFFFF) << 16)
	words[off + 1] = (conf & 0x3FF) | ((tunnel_acc & 0x1F) << 10) | (flags << 15) | meta_top
	return flags

func step_neuron(index: int, sensor_x: int, sensor_y: int, reward: int) -> int:
	var off := index * NEURON_INTS
	var stride := 17 + ((neuron_words[off + 1] >> 28) & 0xF)
	var nbr_off := ((index + stride) % neuron_count) * NEURON_INTS
	var nbr_w0 := neuron_words[nbr_off]
	var nbr_amp_x := s8(nbr_w0)
	var nbr_amp_y := s8(nbr_w0 >> 8)
	var flags := step_neuron_in_place(neuron_words, off, nbr_amp_x, nbr_amp_y, sensor_x, sensor_y, reward, cram_temp)
	total_updates += 1
	if (flags & FLAG_TUNNELED) != 0:
		total_tunnels += 1
	return flags

## Advances a rotating wave slice across the 50,000-QNeuron lattice (plus a full CA sweep on
## the hydration shell) with zero allocations, maintaining 60 FPS in GDScript.
func step_wave(wave_size: int, thermal_stress: int, chaperone_phase: int) -> void:
	step_count += 1
	var count := mini(wave_size, neuron_count)
	var hs := 0
	var tun := 0
	var conf_sum := 0
	var s_x := (thermal_stress - 1) * 14
	var s_y := chaperone_phase - 24
	var rew := -1 if thermal_stress >= 5 else 0

	var idx := wave_cursor
	for _k in range(count):
		# Skip FiberBrain core neurons [PROTEIN_BASE .. PROTEIN_BASE + 319] so force & contact genes stay intact
		if idx < PROTEIN_BASE or idx >= PROTEIN_BASE + 320:
			var off := idx * NEURON_INTS
			var stride := 17 + ((neuron_words[off + 1] >> 28) & 0xF)
			var nbr_off := ((idx + stride) % neuron_count) * NEURON_INTS
			var nbr_w0 := neuron_words[nbr_off]
			var flags := step_neuron_in_place(
				neuron_words, off,
				s8(nbr_w0), s8(nbr_w0 >> 8),
				s_x, s_y, rew, cram_temp
			)
			if (flags & FLAG_HALF_STEP) != 0:
				hs += 1
			if (flags & FLAG_TUNNELED) != 0:
				tun += 1
			conf_sum += neuron_words[off + 1] & 0x3FF
		idx += 1
		if idx >= neuron_count:
			idx = 0

	wave_cursor = idx
	total_updates += count
	total_tunnels += tun
	last_half_step_count = hs
	if count > 0:
		@warning_ignore("integer_division")
		last_avg_confidence = conf_sum / count
	last_mean_energy = 1024 - last_avg_confidence

func get_amp_x(index: int) -> int:
	return s8(neuron_words[index * NEURON_INTS])

func get_amp_y(index: int) -> int:
	return s8(neuron_words[index * NEURON_INTS] >> 8)

func get_confidence(index: int) -> int:
	return neuron_words[index * NEURON_INTS + 1] & 0x3FF

func get_flags(index: int) -> int:
	return (neuron_words[index * NEURON_INTS + 1] >> 15) & 0x7

func get_active_count() -> int:
	var c := 0
	for i in range(neuron_count):
		if get_amp_x(i) > 0:
			c += 1
	return c

func get_hydration_energy(idx: int) -> int:
	return 1023 - get_confidence(idx % HYDRATION_COUNT)

func get_slice_mean_confidence(start: int, count: int, stride: int = 16) -> int:
	var end := mini(neuron_count, start + count)
	var sum := 0
	var n := 0
	var idx := maxi(0, start)
	var st := maxi(1, stride)
	while idx < end:
		sum += neuron_words[idx * NEURON_INTS + 1] & 0x3FF
		n += 1
		idx += st
	@warning_ignore("integer_division")
	return (sum / n) if n > 0 else 512

func get_slice_mean_amp_x(start: int, count: int, stride: int = 16) -> int:
	var end := mini(neuron_count, start + count)
	var sum := 0
	var n := 0
	var idx := maxi(0, start)
	var st := maxi(1, stride)
	while idx < end:
		sum += s8(neuron_words[idx * NEURON_INTS])
		n += 1
		idx += st
	@warning_ignore("integer_division")
	return (sum / n) if n > 0 else 0
