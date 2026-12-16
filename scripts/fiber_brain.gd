class_name FiberBrain
extends RefCounted

## Faithful pure-integer port of BatchRenderer's FiberBrain.java
## (Multi-fiber CRAM Quantum Lattice brain carved out of a QuantumLattice slice).
##
## Layout: [ inputs (0..input_count-1) | hidden ... | outputs (last output_count) ]
## Wiring is slot-independent via SplitMix64; weights are signed Q7 [-127..127]
## backed by Q15 master accumulators for smooth pure-integer learning.

const MIN_WEIGHT := -127
const MAX_WEIGHT := 127

class Genome:
	extends RefCounted
	var size: int
	var fibers: int
	var phase_amp: PackedInt32Array
	var bias: PackedInt32Array
	var fw0: PackedInt32Array
	var fw1: PackedInt32Array
	var weights: PackedInt32Array

	func _init(p_size: int, p_fibers: int) -> void:
		size = p_size
		fibers = p_fibers
		phase_amp = PackedInt32Array(); phase_amp.resize(size)
		bias = PackedInt32Array(); bias.resize(size)
		fw0 = PackedInt32Array(); fw0.resize(size)
		fw1 = PackedInt32Array(); fw1.resize(size)
		weights = PackedInt32Array(); weights.resize(size * fibers)

	func copy_genome() -> Genome:
		var g := Genome.new(size, fibers)
		g.phase_amp = phase_amp.duplicate()
		g.bias = bias.duplicate()
		g.fw0 = fw0.duplicate()
		g.fw1 = fw1.duplicate()
		g.weights = weights.duplicate()
		return g

	func mutate(rate: float, seed_val: int) -> void:
		var st := seed_val
		var thresh := int(clampf(rate, 0.0, 1.0) * 4294967296.0)
		for j in range(size):
			st = QuantumLattice.splitmix64(st)
			if (st & 0xFFFFFFFF) < thresh:
				var h := QuantumLattice.splitmix64(st ^ 0x2222)
				var delta := QuantumLattice.int_gaussian_step(h, 2400)
				if delta == 0:
					delta = 256 if (h & 1) == 0 else -256
				phase_amp[j] = QuantumLattice.clamp_int(
					phase_amp[j] + delta,
					-QuantumLattice.PHASE_CLAMP,
					QuantumLattice.PHASE_CLAMP
				)
			st = QuantumLattice.splitmix64(st)
			if (st & 0xFFFFFFFF) < thresh:
				var db := 1 if (QuantumLattice.ushr64(st, 32) & 1) == 0 else -1
				bias[j] = QuantumLattice.clamp_int(bias[j] + db, -8, 7)
			st = QuantumLattice.splitmix64(st)
			if (st & 0xFFFFFFFF) < thresh:
				var df0 := 1 if (QuantumLattice.ushr64(st, 32) & 1) == 0 else -1
				fw0[j] = QuantumLattice.clamp_int(fw0[j] + df0, -4, 3)
			st = QuantumLattice.splitmix64(st)
			if (st & 0xFFFFFFFF) < thresh:
				var df1 := 1 if (QuantumLattice.ushr64(st, 32) & 1) == 0 else -1
				fw1[j] = QuantumLattice.clamp_int(fw1[j] + df1, -4, 3)
			var row := j * fibers
			for f in range(fibers):
				st = QuantumLattice.splitmix64(st)
				if (st & 0xFFFFFFFF) < thresh:
					var hw := QuantumLattice.splitmix64(st ^ 0x3333)
					var dw := QuantumLattice.int_gaussian_step(hw, 22)
					if dw == 0:
						dw = 4 if (hw & 1) == 0 else -4
					weights[row + f] = QuantumLattice.clamp_int(
						weights[row + f] + dw,
						MIN_WEIGHT,
						MAX_WEIGHT
					)

var lattice: QuantumLattice
var base: int
var size: int
var input_count: int
var output_count: int
var fibers: int

var source: PackedInt32Array
var weight: PackedInt32Array
var inputs: PackedFloat32Array
var outputs: PackedFloat32Array
var anchor_x: PackedInt32Array
var anchor_y: PackedInt32Array
var hidden_bias_cache: PackedInt32Array
var cur_amp_x: PackedInt32Array
var cur_amp_y: PackedInt32Array
var out_acc: PackedInt32Array
var weight_acc: PackedInt32Array
var hid_err: PackedInt32Array
var out_err_buf: PackedInt32Array
var mix_steps: int = 3
var rng_state: int = 0

func _init(
	p_lattice: QuantumLattice, p_base: int, p_size: int,
	p_input_count: int, p_output_count: int, p_fibers: int
) -> void:
	assert(p_lattice != null)
	assert(p_input_count >= 1 and p_output_count >= 1 and p_fibers >= 2)
	assert(p_size >= p_input_count + p_output_count)
	assert(p_base >= 0 and p_base + p_size <= p_lattice.neuron_count)

	lattice = p_lattice
	base = p_base
	size = p_size
	input_count = p_input_count
	output_count = p_output_count
	fibers = p_fibers

	source = PackedInt32Array(); source.resize(size * fibers)
	weight = PackedInt32Array(); weight.resize(size * fibers)
	inputs = PackedFloat32Array(); inputs.resize(input_count)
	outputs = PackedFloat32Array(); outputs.resize(output_count)
	anchor_x = PackedInt32Array(); anchor_x.resize(size)
	anchor_y = PackedInt32Array(); anchor_y.resize(size)
	hidden_bias_cache = PackedInt32Array(); hidden_bias_cache.resize(size)
	cur_amp_x = PackedInt32Array(); cur_amp_x.resize(size)
	cur_amp_y = PackedInt32Array(); cur_amp_y.resize(size)
	out_acc = PackedInt32Array(); out_acc.resize(output_count)
	weight_acc = PackedInt32Array(); weight_acc.resize(size * fibers)
	hid_err = PackedInt32Array(); hid_err.resize(size)
	out_err_buf = PackedInt32Array(); out_err_buf.resize(output_count)

	var lseed := lattice.seed
	rng_state = QuantumLattice.splitmix64(lseed ^ ((base + 1) * QuantumLattice.GOLDEN64))

	var first_output := size - output_count
	var hidden_count := first_output - input_count
	var w_span := MAX_WEIGHT - MIN_WEIGHT + 1

	for j in range(size):
		var limit := first_output if j >= first_output else j
		for k in range(fibers):
			var shift56 := (k + 1) << 56
			var h_source := QuantumLattice.splitmix64(lseed ^ (j * QuantumLattice.GOLDEN64) ^ shift56)
			var h_weight := QuantumLattice.splitmix64(lseed ^ ((base + j) * QuantumLattice.GOLDEN64) ^ shift56)
			var src := 0
			if j < input_count:
				src = j
			elif j < first_output:
				var h_idx := j - input_count
				if k < input_count:
					src = (h_idx + k) % input_count
				elif j > input_count:
					var avail_hidden := j - input_count
					var pick := int((QuantumLattice.ushr64(h_source, 8) & 0x7FFFFFFF) % avail_hidden)
					src = input_count + ((pick + (k - input_count)) % avail_hidden)
				else:
					src = int((QuantumLattice.ushr64(h_source, 8) & 0x7FFFFFFF) % limit)
			else:
				var o_idx := j - first_output
				if k < 2:
					src = (o_idx * 2 + k) % input_count
				elif hidden_count > 0:
					var span := fibers - 2
					@warning_ignore("integer_division")
					var step := maxi(1, hidden_count / maxi(1, span))
					@warning_ignore("integer_division")
					var o_stride := maxi(1, hidden_count / maxi(1, output_count))
					var offset := (o_idx * o_stride + (k - 2) * step + int((QuantumLattice.ushr64(h_source, 8) & 0x7FFFFFFF) % maxi(1, step))) % hidden_count
					src = input_count + offset
				else:
					src = int((QuantumLattice.ushr64(h_source, 8) & 0x7FFFFFFF) % limit)
			source[j * fibers + k] = src
			var w_val := int((QuantumLattice.ushr64(h_weight, 40) & 0x7FFFFFFF) % w_span)
			weight[j * fibers + k] = MIN_WEIGHT + w_val
	_sync_weight_acc()

func _sync_weight_acc() -> void:
	for i in range(weight.size()):
		weight_acc[i] = weight[i] << 8

func set_mix_steps(n: int) -> void:
	mix_steps = maxi(1, n)

func set_input(i: int, v: float) -> void:
	inputs[i] = clampf(v, -1.0, 1.0)

func randomize_small(seed_val: int, max_abs_weight: int) -> void:
	var w := lattice.neuron_words
	var st := QuantumLattice.splitmix64(seed_val)
	var cap := QuantumLattice.clamp_int(max_abs_weight, 1, MAX_WEIGHT)
	var span := 2 * cap + 1
	for j in range(size):
		st = QuantumLattice.splitmix64(st)
		var bias := int(QuantumLattice.ushr64(st, 20) & 0x3) - 2
		QuantumLattice.set_neuron_genes(w, (base + j) * QuantumLattice.NEURON_INTS, 0, bias, 0, 0)
		var row := j * fibers
		for f in range(fibers):
			st = QuantumLattice.splitmix64(st)
			var wv := int((QuantumLattice.ushr64(st, 32) & 0x7FFFFFFF) % span)
			weight[row + f] = wv - cap
	_sync_weight_acc()

func snapshot() -> Genome:
	var w := lattice.neuron_words
	var g := Genome.new(size, fibers)
	for j in range(size):
		var off := (base + j) * QuantumLattice.NEURON_INTS
		g.phase_amp[j] = QuantumLattice.s16(w[off] >> 16)
		var w1 := w[off + 1]
		g.bias[j] = QuantumLattice.s4(w1 >> 18)
		g.fw0[j] = QuantumLattice.s3(w1 >> 22)
		g.fw1[j] = QuantumLattice.s3(w1 >> 25)
	g.weights = weight.duplicate()
	return g

func load_genome(g: Genome) -> void:
	assert(g != null and g.size == size and g.fibers == fibers)
	var w := lattice.neuron_words
	for j in range(size):
		QuantumLattice.set_neuron_genes(
			w, (base + j) * QuantumLattice.NEURON_INTS,
			g.phase_amp[j], g.bias[j], g.fw0[j], g.fw1[j]
		)
	weight = g.weights.duplicate()
	_sync_weight_acc()

## Zero-float pure-integer forward evaluation: takes Q7 inputs in [-127..127]
## and writes Q7 outputs in [-127..127] into out_q7.
func eval_pure_int(in_q7: PackedInt32Array, out_q7: PackedInt32Array) -> void:
	var w := lattice.neuron_words
	var first_out := size - output_count

	for j in range(input_count):
		cur_amp_x[j] = QuantumLattice.clamp_int(in_q7[j], -127, 127)

	for j in range(input_count, first_out):
		var off := (base + j) * QuantumLattice.NEURON_INTS
		var w1 := w[off + 1]
		var bias := QuantumLattice.s4(w1 >> 18)
		var fw0 := QuantumLattice.s3(w1 >> 22)
		var row := j * fibers
		var dot_x := 0
		for k in range(fibers):
			dot_x += weight[row + k] * cur_amp_x[source[row + k]]
		var hidden_bias := (bias << 3) + (fw0 << 1)
		hidden_bias_cache[j] = hidden_bias
		var field_x := (dot_x >> 6) + hidden_bias
		anchor_x[j] = field_x
		cur_amp_x[j] = QuantumLattice.int_tanh64_fast(field_x)

	for _s in range(1, mix_steps):
		for j in range(input_count, first_out):
			var row := j * fibers
			var dot_x := 0
			for k in range(fibers):
				dot_x += weight[row + k] * cur_amp_x[source[row + k]]
			var field_x := ((anchor_x[j] * 3) + (dot_x >> 6) + hidden_bias_cache[j]) >> 2
			cur_amp_x[j] = QuantumLattice.int_tanh64_fast(field_x)

	for o in range(output_count):
		out_acc[o] = 0
	for h in range(input_count, first_out):
		var off := (base + h) * QuantumLattice.NEURON_INTS
		var phase_amp := QuantumLattice.s16(w[off] >> 16)
		var o_a := (h - input_count) % output_count
		out_acc[o_a] += (phase_amp * cur_amp_x[h]) >> 13

	for o in range(output_count):
		var j := first_out + o
		var off := (base + j) * QuantumLattice.NEURON_INTS
		var phase_amp := QuantumLattice.s16(w[off] >> 16)
		var bias := QuantumLattice.s4(w[off + 1] >> 18)
		var row := j * fibers
		var dot_x := 0
		for k in range(fibers):
			dot_x += weight[row + k] * cur_amp_x[source[row + k]]
		var total_field := (dot_x >> 6) + out_acc[o] + (phase_amp >> 7) + (bias << 2)
		out_acc[o] = total_field
		if o < out_q7.size():
			out_q7[o] = QuantumLattice.int_tanh64_fast(total_field >> 1)

func train_regression(target_q7: PackedInt32Array, lr_q4: int, decay_shift: int) -> void:
	for o in range(output_count):
		var pred_q7 := QuantumLattice.int_tanh64_fast(out_acc[o] >> 1)
		var err := (target_q7[o] - pred_q7) << 1
		out_err_buf[o] = QuantumLattice.clamp_int(err, -512, 512)
	_backprop_out_err(lr_q4, decay_shift)

func _backprop_out_err(lr_q4: int, decay_shift: int) -> void:
	var w := lattice.neuron_words
	var first_out := size - output_count
	var w_min_acc := MIN_WEIGHT * 256
	var w_max_acc := MAX_WEIGHT * 256

	for h in range(first_out):
		hid_err[h] = 0

	for o in range(output_count):
		var err_q8 := out_err_buf[o]
		if err_q8 == 0:
			continue
		var out_j := first_out + o
		var out_word_off := (base + out_j) * QuantumLattice.NEURON_INTS
		var w0 := w[out_word_off]
		var phase_amp := QuantumLattice.s16(w0 >> 16)
		var new_phase := QuantumLattice.clamp_int(
			phase_amp + ((err_q8 * lr_q4) >> 5),
			-QuantumLattice.PHASE_CLAMP,
			QuantumLattice.PHASE_CLAMP
		)
		w[out_word_off] = (w0 & 0xFFFF) | ((new_phase & 0xFFFF) << 16)

		var row := out_j * fibers
		for k in range(fibers):
			var idx := row + k
			var src := source[idx]
			var src_amp := cur_amp_x[src]
			var old_w := weight[idx]
			hid_err[src] += (err_q8 * old_w) >> 5

			var delta := (err_q8 * src_amp * lr_q4) >> 10
			var acc := weight_acc[idx] + delta
			if decay_shift > 0:
				acc -= (acc >> decay_shift)
			acc = QuantumLattice.clamp_int(acc, w_min_acc, w_max_acc)
			weight_acc[idx] = acc
			weight[idx] = acc >> 8

	for h in range(first_out - 1, input_count - 1, -1):
		var o_a := (h - input_count) % output_count
		var err_q8 := out_err_buf[o_a]
		if err_q8 != 0:
			var h_word_off := (base + h) * QuantumLattice.NEURON_INTS
			var hw0 := w[h_word_off]
			var h_phase := QuantumLattice.s16(hw0 >> 16)
			hid_err[h] += (err_q8 * (h_phase >> 7)) >> 7
			var new_h_phase := QuantumLattice.clamp_int(
				h_phase + ((err_q8 * cur_amp_x[h] * lr_q4) >> 10),
				-QuantumLattice.PHASE_CLAMP,
				QuantumLattice.PHASE_CLAMP
			)
			w[h_word_off] = (hw0 & 0xFFFF) | ((new_h_phase & 0xFFFF) << 16)

		var abs_amp := -cur_amp_x[h] if cur_amp_x[h] < 0 else cur_amp_x[h]
		var rem := 128 - abs_amp
		var deriv_q7 := maxi(2, (rem * rem) >> 6)
		var g_h := QuantumLattice.clamp_int((hid_err[h] * deriv_q7) >> 7, -1024, 1024)
		if g_h == 0:
			continue

		var row := h * fibers
		for k in range(fibers):
			var idx := row + k
			var src := source[idx]
			var src_amp := cur_amp_x[src]
			var old_w := weight[idx]
			if src >= input_count:
				hid_err[src] += (g_h * old_w) >> 5
			var delta := (g_h * src_amp * lr_q4) >> 10
			var acc := weight_acc[idx] + delta
			if decay_shift > 0:
				acc -= (acc >> decay_shift)
			acc = QuantumLattice.clamp_int(acc, w_min_acc, w_max_acc)
			weight_acc[idx] = acc
			weight[idx] = acc >> 8
