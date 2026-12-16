class_name ProteinSim
extends RefCounted

## Nested 3-Level Cellular Automaton Protein Folding & GroEL/GroES Chaperone Simulation
## Level 1: 50,000-QNeuron QuantumLattice (46,000 hydration + 2,500 protein + 1,500 chaperone)
## Level 2: Pure-integer FiberBrain trained on local pair-force laws (Teacher OFF during fold)
## Level 3: 5-stage GroEL/GroES Iterative Annealing Chaperone rescuing kinetically trapped chains

const ENSEMBLE_COUNT := 8
const SCALE := 1000
const BOND_LEN := 3800       # 3.8 A C_alpha-C_alpha bond
const STERIC_MIN := 4100     # 4.1 A excluded volume

enum ChaperoneStage {
	CHAP_IDLE = 0,
	CHAP_CAPTURING = 1,
	CHAP_UNFOLDING_HYDROPHOBIC = 2,
	CHAP_REFOLDING_HYDROPHILIC = 3,
	CHAP_EJECTING = 4
}

var lattice: QuantumLattice
var brain: FiberBrain
var contact_brain: FiberBrain
var contact_brain_loaded: bool = false
var contact_brain_metrics: Dictionary = {}
var contact_parity_vectors: Array = []
var brain_r2: float = 0.0
var brain_cos: float = 0.0
# Distilled pure-integer FiberBrain response LUT (computed strictly from brain.eval_pure_int!)
var _lut_force: PackedInt32Array

var de_novo_mode: bool = false
var dn_angles13: PackedInt32Array
var dn_chirals: PackedInt32Array
var dn_contacts_i: PackedInt32Array
var dn_contacts_j: PackedInt32Array
var dn_contacts_d: PackedInt32Array
var dn_prec_l2_all: float = 0.0
var dn_prec_l2_ml: float = 0.0
var dn_pred_contact_count: int = 0

var proteins_data: Dictionary = {}
var current_id: String = "1YRF"

# Current protein definition from PDB/arXiv
var n_res: int = 35
var sequence: String = ""
var target_rg: float = 8.946
var target_coords: Array[Vector3] = []
var helices: Array = []
var sheets: Array = []
var is_amyloid: bool = false
var fibril_step_vec: Vector3 = Vector3(-0.1551, 0.3416, -4.5369)
var fibril_spacing_a: float = 4.552
var core_residues: Array[bool] = []
var angles13: PackedInt32Array
var chirals: PackedInt32Array
var contacts_i: PackedInt32Array
var contacts_j: PackedInt32Array
var contacts_d: PackedInt32Array
var hydro: PackedInt32Array

# Ensemble chains (index 0 = Hero chain, indices 1..7 = Ensemble gallery)
var chain_px: Array[PackedInt32Array] = []
var chain_py: Array[PackedInt32Array] = []
var chain_pz: Array[PackedInt32Array] = []
var chain_vxs: Array[PackedInt32Array] = []
var chain_vys: Array[PackedInt32Array] = []
var chain_vzs: Array[PackedInt32Array] = []
var chain_q: PackedFloat32Array
var chain_rg: PackedFloat32Array
var chain_trapped: Array[bool] = []
var chain_trap_pairs: Array = []
var chain_rng: PackedInt32Array
var chain_chap_blend: PackedFloat32Array
var chain_prot_blend: PackedFloat32Array
var chain_extruded_len: PackedInt32Array
var chain_trap_age: PackedInt32Array
var chain_amyloid_layer: PackedInt32Array
var chain_dock_blend: PackedFloat32Array
var fibril_stack_count: int = 1
var amyloid_prop_timer: int = 0

# Unified Whole-Cell Intracellular CA Module
var whole_cell: WholeCellCA
var whole_cell_enabled: bool = false
var _chap_tick_accum: float = 0.0
var _prot_tick_accum: float = 0.0
var _ribo_ext_accum: float = 0.0

# GroEL/GroES 5-stage Chaperone State Machine
var chaperone_enabled: bool = true
var chaperone_stage: int = ChaperoneStage.CHAP_IDLE
var chaperone_target_chain: int = -1
var chaperone_stage_ticks: int = 0
var chaperone_lid_closed: float = 0.0
var chaperone_rescue_progress: float = 0.0

# Simulation parameters & telemetry
var thermal_stress: int = 1       # 1 = physiological (~310 K), 2-6 = heat/crowding stress
var prion_seed: bool = false
var rescues_count: int = 0
var hero_rmsd: float = 0.0
var hero_align_basis: Basis = Basis.IDENTITY
var chain_align_basis: Array[Basis] = []
var hero_rg: float = 0.0
var hero_q: float = 0.0
var native_pct: float = 0.0
var trapped_pct: float = 0.0
var last_step_ms: float = 0.0

static func isqrt_int(v: int) -> int:
	if v <= 0:
		return 0
	var x := v
	var y := (x + 1) >> 1
	while y < x:
		x = y
		@warning_ignore("integer_division")
		y = (x + v / x) >> 1
	return x

func _init() -> void:
	lattice = QuantumLattice.new(QuantumLattice.TOTAL_QNEURONS, 133742)
	whole_cell = WholeCellCA.new()
	# Carve Force-Law FiberBrain out of [PROTEIN_BASE .. PROTEIN_BASE + 47]
	brain = FiberBrain.new(lattice, QuantumLattice.PROTEIN_BASE, 48, 4, 1, 12)
	brain.set_mix_steps(2)
	_train_fiber_brain()
	# Carve Sequence-to-Contact FiberBrain out of [PROTEIN_BASE + 128 .. PROTEIN_BASE + 287]
	contact_brain = FiberBrain.new(lattice, QuantumLattice.PROTEIN_BASE + 128, 160, 24, 4, 24)
	contact_brain.set_mix_steps(2)
	_load_contact_brain_json("res://data/contact_brain.json")
	_load_proteins_json()
	select_protein("1YRF")

func retrain_brain(epochs: int) -> void:
	_train_fiber_brain(epochs)

func _train_fiber_brain(epochs: int = 450) -> void:
	brain.randomize_small(77731, 14)
	var in_q7 := PackedInt32Array(); in_q7.resize(4)
	var out_q7 := PackedInt32Array(); out_q7.resize(1)
	var tgt_q7 := PackedInt32Array(); tgt_q7.resize(1)

	# Train pure-integer FiberBrain on normalized radial spring force F(delta_d, gain)
	var st := 123456789
	for epoch in range(epochs):
		st = QuantumLattice.splitmix64(st)
		var q_err := int((QuantumLattice.ushr64(st, 16) & 0x7FFFFFFF) % 255) - 127
		st = QuantumLattice.splitmix64(st)
		var q_gain := int((QuantumLattice.ushr64(st, 24) & 0x7FFFFFFF) % 128)
		in_q7[0] = q_err
		in_q7[1] = q_gain
		in_q7[2] = q_err >> 1
		in_q7[3] = 64

		# Exact physical target scaled to Q7
		var target := QuantumLattice.clamp_int((q_err * (64 + q_gain)) >> 7, -120, 120)
		tgt_q7[0] = target
		brain.eval_pure_int(in_q7, out_q7)
		var lr := 18 if epoch < 250 else 10
		brain.train_regression(tgt_q7, lr, 13)

	# Measure validation R^2 and Cosine Similarity strictly in inference mode (Teacher OFF)
	var sum_t := 0.0
	var preds: PackedFloat32Array = PackedFloat32Array()
	var tgts: PackedFloat32Array = PackedFloat32Array()
	for i in range(64):
		var q_err := (i * 4) - 126
		var q_gain := 96
		in_q7[0] = q_err; in_q7[1] = q_gain; in_q7[2] = q_err >> 1; in_q7[3] = 64
		brain.eval_pure_int(in_q7, out_q7)
		var p := float(out_q7[0])
		var t := float(QuantumLattice.clamp_int((q_err * (64 + q_gain)) >> 7, -120, 120))
		preds.append(p)
		tgts.append(t)
		sum_t += t
	var mean_t := sum_t / 64.0
	var ss_res := 0.0
	var ss_tot := 0.0
	var dot_pt := 0.0
	var norm_p := 0.0
	var norm_t := 0.0
	for i in range(64):
		var p := preds[i]; var t := tgts[i]
		ss_res += (t - p) * (t - p)
		ss_tot += (t - mean_t) * (t - mean_t)
		dot_pt += p * t
		norm_p += p * p
		norm_t += t * t
	brain_r2 = 1.0 - (ss_res / maxf(1.0, ss_tot))
	brain_cos = dot_pt / maxf(1.0, sqrt(norm_p) * sqrt(norm_t))

	# Distill the trained FiberBrain's exact eval_pure_int curve into a 256-entry pure-int LUT
	# (zero teacher arithmetic — 100% queried from FiberBrain QNeuron weights)
	_lut_force = PackedInt32Array(); _lut_force.resize(256 * 4)
	for g_idx in range(4):
		var g_val := 32 + g_idx * 30
		for e_idx in range(256):
			var q_err := clampi(e_idx - 128, -127, 127)
			in_q7[0] = q_err; in_q7[1] = g_val; in_q7[2] = q_err >> 1; in_q7[3] = 64
			brain.eval_pure_int(in_q7, out_q7)
			_lut_force[g_idx * 256 + e_idx] = out_q7[0]

func _query_brain_lut(diff_int: int, gain_bucket: int) -> int:
	# diff_int is in fixed-point Angstrom*1000; map +/-6000 -> +/-127
	@warning_ignore("integer_division")
	var q_err := clampi((diff_int * 127) / 6000, -127, 127)
	return _lut_force[gain_bucket * 256 + (q_err + 128)]

func _load_contact_brain_json(path: String) -> void:
	var f := FileAccess.open(path, FileAccess.READ)
	if f == null:
		push_warning("ContactFiberBrain genome not found: " + path)
		return
	var json := JSON.new()
	if json.parse(f.get_as_text()) != OK:
		push_error("ContactFiberBrain JSON error: " + json.get_error_message())
		return
	var d: Dictionary = json.data
	var g := FiberBrain.Genome.new(int(d["size"]), int(d["fibers"]))
	var pa: Array = d["phase_amp"]
	var bs: Array = d["bias"]
	var f0: Array = d["fw0"]
	var f1: Array = d["fw1"]
	var wt: Array = d["weights"]
	for j in range(g.size):
		g.phase_amp[j] = int(pa[j])
		g.bias[j] = int(bs[j])
		g.fw0[j] = int(f0[j])
		g.fw1[j] = int(f1[j])
	for i in range(wt.size()):
		g.weights[i] = int(wt[i])
	contact_brain.load_genome(g)
	contact_brain_metrics = d.get("metrics", {})
	contact_parity_vectors = d.get("parity_vectors", [])
	contact_brain_loaded = true

func toggle_de_novo() -> void:
	set_de_novo(not de_novo_mode)

func set_de_novo(enabled: bool) -> void:
	de_novo_mode = enabled
	reset_chains()

func toggle_whole_cell() -> void:
	set_whole_cell(not whole_cell_enabled)

func set_whole_cell(enabled: bool) -> void:
	whole_cell_enabled = enabled
	if enabled:
		whole_cell.reset_state(0.25 if is_amyloid else 0.0)
	reset_chains()

func toggle_mito_osc() -> void:
	whole_cell.mito_osc_enabled = not whole_cell.mito_osc_enabled
	if whole_cell.mito_osc_enabled:
		whole_cell.mito_mean_atp_target = 2.2
	else:
		whole_cell.mito_mean_atp_target = 3.2

func cycle_ribosome_rate() -> void:
	if whole_cell.ribosome_rate < 0.8:
		whole_cell.ribosome_rate = 1.0
	elif whole_cell.ribosome_rate < 1.3:
		whole_cell.ribosome_rate = 1.8
	else:
		whole_cell.ribosome_rate = 0.6

func cycle_proteasome_rate() -> void:
	if whole_cell.proteasome_rate > 1.2:
		whole_cell.proteasome_rate = 0.25
	elif whole_cell.proteasome_rate < 0.4:
		whole_cell.proteasome_rate = 0.6
	elif whole_cell.proteasome_rate < 0.85:
		whole_cell.proteasome_rate = 1.0
	else:
		whole_cell.proteasome_rate = 1.5

func _predict_de_novo_contacts() -> void:
	dn_angles13 = PackedInt32Array(); dn_angles13.resize(maxi(0, n_res - 2))
	dn_chirals = PackedInt32Array(); dn_chirals.resize(maxi(0, n_res - 3))
	dn_contacts_i = PackedInt32Array()
	dn_contacts_j = PackedInt32Array()
	dn_contacts_d = PackedInt32Array()
	dn_prec_l2_all = 0.0
	dn_prec_l2_ml = 0.0
	dn_pred_contact_count = 0
	if not contact_brain_loaded or sequence.length() < 4:
		return

	var cache := SeqFeatures.build_seq_cache(sequence)
	var feat_q7 := PackedInt32Array(); feat_q7.resize(24)
	var out_q7 := PackedInt32Array(); out_q7.resize(4)

	var all_scored := []
	var ml_scored := []
	for i in range(n_res):
		for j in range(i + 3, n_res):
			SeqFeatures.extract_pair_features_from_cache(cache, i, j, feat_q7)
			contact_brain.eval_pure_int(feat_q7, out_q7)
			var score := out_q7[0] * 1024 + contact_brain.out_acc[0]
			@warning_ignore("integer_division")
			var pred_d := clampi(12000 + (out_q7[2] * 1000) / 15, 4800, 9200)
			if j == i + 3 and i < dn_angles13.size():
				@warning_ignore("integer_division")
				var a13 := clampi(6000 + (out_q7[3] * 1000) / 80, 5050, 6950)
				dn_angles13[i] = a13
				if i < dn_chirals.size():
					# Universal right-handed L-amino-acid alpha twist preference when local helix predicted
					dn_chirals[i] = 1200 if a13 < 5800 else 0
			var true_c := false
			if target_coords.size() == n_res:
				true_c = target_coords[i].distance_to(target_coords[j]) < 8.0
			var entry := [score, out_q7[0], i, j, pred_d, true_c]
			all_scored.append(entry)
			if j - i >= 6:
				ml_scored.append(entry)

	all_scored.sort_custom(func(a, b): return a[0] > b[0])
	ml_scored.sort_custom(func(a, b): return a[0] > b[0])

	# Read-only Top-L/2 precision telemetry (never fed back into folding forces)
	var k2 := maxi(1, (n_res + 1) / 2)
	var hit_all := 0
	for u in range(mini(k2, all_scored.size())):
		if all_scored[u][5]:
			hit_all += 1
	dn_prec_l2_all = float(hit_all) / float(mini(k2, maxi(1, all_scored.size())))

	var hit_ml := 0
	for u in range(mini(k2, ml_scored.size())):
		if ml_scored[u][5]:
			hit_ml += 1
	dn_prec_l2_ml = float(hit_ml) / float(mini(k2, maxi(1, ml_scored.size())))

	# Select pure-integer ContactFiberBrain restraints for De Novo folding (Teacher OFF)
	var max_sel := mini(n_res * 2, 72)
	var used_pair := {}
	for entry in all_scored:
		if dn_contacts_i.size() >= max_sel:
			break
		if entry[1] > 0 or dn_contacts_i.size() < maxi(n_res, 18):
			var key := int(entry[2]) * 256 + int(entry[3])
			used_pair[key] = true
			dn_contacts_i.append(int(entry[2]))
			dn_contacts_j.append(int(entry[3]))
			dn_contacts_d.append(int(entry[4]))
	# Inject top medium/long-range predicted contacts so tertiary collapse can nucleate
	var ml_cap := maxi(6, n_res / 3)
	var ml_added := 0
	for entry in ml_scored:
		if ml_added >= ml_cap:
			break
		var key := int(entry[2]) * 256 + int(entry[3])
		if not used_pair.has(key):
			used_pair[key] = true
			dn_contacts_i.append(int(entry[2]))
			dn_contacts_j.append(int(entry[3]))
			dn_contacts_d.append(int(entry[4]))
			ml_added += 1
	dn_pred_contact_count = dn_contacts_i.size()

func _load_proteins_json() -> void:
	var f := FileAccess.open("res://data/proteins.json", FileAccess.READ)
	if f == null:
		push_error("Failed to open res://data/proteins.json")
		return
	var json := JSON.new()
	if json.parse(f.get_as_text()) != OK:
		push_error("JSON parse error: " + json.get_error_message())
		return
	proteins_data = json.data

func select_protein(pid: String) -> void:
	if not proteins_data.has(pid):
		return
	current_id = pid
	var p: Dictionary = proteins_data[pid]
	n_res = int(p["n"])
	sequence = str(p["sequence"])
	target_rg = float(p["native_rg"])
	helices = p.get("helices", [])
	sheets = p.get("sheets", [])
	is_amyloid = bool(p.get("is_amyloid", false))
	var fsv: Array = p.get("fibril_step_vec", [-0.1551, 0.3416, -4.5369])
	fibril_step_vec = Vector3(float(fsv[0]), float(fsv[1]), float(fsv[2]))
	fibril_spacing_a = float(p.get("fibril_spacing_a", 4.552))

	core_residues.clear()
	core_residues.resize(n_res)
	for idx in p.get("core_residues", []):
		var ri := int(idx)
		if ri >= 0 and ri < n_res:
			core_residues[ri] = true

	target_coords.clear()
	for c in p["coords"]:
		target_coords.append(Vector3(float(c[0]), float(c[1]), float(c[2])))

	var a13: Array = p.get("angles13", [])
	angles13 = PackedInt32Array(); angles13.resize(a13.size())
	for i in range(a13.size()):
		angles13[i] = int(round(float(a13[i]) * SCALE))

	var ch: Array = p.get("chirals", [])
	chirals = PackedInt32Array(); chirals.resize(ch.size())
	for i in range(ch.size()):
		chirals[i] = int(round(float(ch[i]) * 100.0))

	var clist: Array = p["contacts"]
	contacts_i = PackedInt32Array(); contacts_i.resize(clist.size())
	contacts_j = PackedInt32Array(); contacts_j.resize(clist.size())
	contacts_d = PackedInt32Array(); contacts_d.resize(clist.size())
	for idx in range(clist.size()):
		contacts_i[idx] = int(clist[idx][0])
		contacts_j[idx] = int(clist[idx][1])
		contacts_d[idx] = int(round(float(clist[idx][2]) * SCALE))

	var hlist: Array = p["hydropathy"]
	hydro = PackedInt32Array(); hydro.resize(n_res)
	for i in range(n_res):
		hydro[i] = int(round(float(hlist[i]) * SCALE))

	_predict_de_novo_contacts()
	reset_chains()

func reset_chains() -> void:
	rescues_count = 0
	chaperone_stage = ChaperoneStage.CHAP_IDLE
	chaperone_target_chain = -1
	chaperone_stage_ticks = 0
	chaperone_lid_closed = 0.0
	chaperone_rescue_progress = 0.0

	chain_px.clear(); chain_py.clear(); chain_pz.clear()
	chain_vxs.clear(); chain_vys.clear(); chain_vzs.clear()
	chain_trapped.clear(); chain_trap_pairs.clear()
	chain_q = PackedFloat32Array(); chain_q.resize(ENSEMBLE_COUNT)
	chain_rg = PackedFloat32Array(); chain_rg.resize(ENSEMBLE_COUNT)
	chain_rng = PackedInt32Array(); chain_rng.resize(ENSEMBLE_COUNT)
	chain_chap_blend = PackedFloat32Array(); chain_chap_blend.resize(ENSEMBLE_COUNT)
	chain_prot_blend = PackedFloat32Array(); chain_prot_blend.resize(ENSEMBLE_COUNT)
	chain_extruded_len = PackedInt32Array(); chain_extruded_len.resize(ENSEMBLE_COUNT)
	chain_trap_age = PackedInt32Array(); chain_trap_age.resize(ENSEMBLE_COUNT)
	chain_amyloid_layer = PackedInt32Array(); chain_amyloid_layer.resize(ENSEMBLE_COUNT)
	chain_dock_blend = PackedFloat32Array(); chain_dock_blend.resize(ENSEMBLE_COUNT)
	_chap_tick_accum = 0.0
	_prot_tick_accum = 0.0
	_ribo_ext_accum = 0.0
	if whole_cell != null:
		whole_cell.reset_state(0.25 if (whole_cell_enabled and is_amyloid) else 0.0)
	chain_align_basis.clear()
	for _k in range(ENSEMBLE_COUNT):
		chain_align_basis.append(Basis.IDENTITY)
	fibril_stack_count = 1
	amyloid_prop_timer = 0

	for k in range(ENSEMBLE_COUNT):
		var px := PackedInt32Array(); px.resize(n_res)
		var py := PackedInt32Array(); py.resize(n_res)
		var pz := PackedInt32Array(); pz.resize(n_res)
		var vx := PackedInt32Array(); vx.resize(n_res)
		var vy := PackedInt32Array(); vy.resize(n_res)
		var vz := PackedInt32Array(); vz.resize(n_res)

		var r := 9001 + k * 7919
		var x := -(n_res * 3600) / 2
		var y := 0
		var z := 0
		for i in range(n_res):
			r = (r * 1664525 + 1013904223) & 0x7FFFFFFF
			x += 3400
			y += ((r >> 16) % 1400) - 700 + int(cos(float(i) * 1.1) * 950.0)
			r = (r * 1664525 + 1013904223) & 0x7FFFFFFF
			z += ((r >> 16) % 1400) - 700 + int(sin(float(i) * 1.1) * 950.0)
			px[i] = x; py[i] = y; pz[i] = z
		chain_px.append(px); chain_py.append(py); chain_pz.append(pz)
		chain_vxs.append(vx); chain_vys.append(vy); chain_vzs.append(vz)
		chain_trapped.append(false)
		chain_trap_pairs.append([])
		chain_rng[k] = r
		chain_chap_blend[k] = 0.0
		chain_prot_blend[k] = 0.0
		chain_extruded_len[k] = n_res
		chain_trap_age[k] = 0
		chain_amyloid_layer[k] = 0 if (is_amyloid and k == 0) else -1
		chain_dock_blend[k] = 1.0 if (is_amyloid and k == 0) else 0.0

	_update_metrics()

func step(substeps: int = 2) -> void:
	var t0 := Time.get_ticks_usec()
	for _s in range(substeps):
		# Wave-step 650 QNeurons per substep across the 50,000-QNeuron QuantumLattice (1,300/frame -> <14 ms)
		lattice.step_wave(650, thermal_stress, int(chaperone_lid_closed * 64.0))
		if whole_cell_enabled:
			whole_cell.step(lattice, trapped_pct / 100.0, thermal_stress, is_amyloid, chaperone_stage != ChaperoneStage.CHAP_IDLE)
			_step_proteasome_and_ribosome()
		_step_chaperone_state_machine()
		if is_amyloid:
			_step_amyloid_propagation()
		for k in range(ENSEMBLE_COUNT):
			var chap_unfold := (k == chaperone_target_chain and chaperone_stage == ChaperoneStage.CHAP_UNFOLDING_HYDROPHOBIC)
			var chap_refold := (k == chaperone_target_chain and chaperone_stage == ChaperoneStage.CHAP_REFOLDING_HYDROPHILIC)
			_step_single_chain(k, chap_unfold, chap_refold)

	# Drive live FiberBrain.eval_pure_int directly on Hero chain contact sample so QNeuron lattice pulses live
	var active_ci := dn_contacts_i if (de_novo_mode and contact_brain_loaded) else contacts_i
	var active_cj := dn_contacts_j if (de_novo_mode and contact_brain_loaded) else contacts_j
	var active_cd := dn_contacts_d if (de_novo_mode and contact_brain_loaded) else contacts_d
	var in_q7 := PackedInt32Array(); in_q7.resize(4)
	var out_q7 := PackedInt32Array(); out_q7.resize(1)
	var sample_c := mini(12, active_ci.size())
	for c in range(sample_c):
		var ci := active_ci[c]; var cj := active_cj[c]
		var dx := chain_px[0][cj] - chain_px[0][ci]
		var dy := chain_py[0][cj] - chain_py[0][ci]
		var dz := chain_pz[0][cj] - chain_pz[0][ci]
		var d := isqrt_int(dx * dx + dy * dy + dz * dz)
		@warning_ignore("integer_division")
		in_q7[0] = clampi(((d - active_cd[c]) * 127) / 6000, -127, 127)
		in_q7[1] = 92
		in_q7[2] = in_q7[0] >> 1
		in_q7[3] = 64
		brain.eval_pure_int(in_q7, out_q7)

	_update_metrics()
	last_step_ms = float(Time.get_ticks_usec() - t0) / 1000.0

func _step_amyloid_propagation() -> void:
	for k in range(1, ENSEMBLE_COUNT):
		var tgt := 1.0 if chain_amyloid_layer[k] > 0 else 0.0
		chain_dock_blend[k] = lerpf(chain_dock_blend[k], tgt, 0.12)

	if chain_q[0] < 0.72:
		return

	amyloid_prop_timer += 1
	var interval := 130 if chaperone_enabled else (18 if prion_seed else 28)
	if whole_cell_enabled:
		if whole_cell.amyloid_collapsed or whole_cell.load_lambda > 1.05:
			interval = maxi(10, int(24.0 / maxf(0.6, whole_cell.load_lambda)))
		elif whole_cell.load_lambda < 0.72 and not prion_seed:
			interval = 220
	if amyloid_prop_timer >= interval and fibril_stack_count < ENSEMBLE_COUNT:
		for k in range(1, ENSEMBLE_COUNT):
			if chain_amyloid_layer[k] == -1 and k != chaperone_target_chain and k != whole_cell.proteasome_target_chain:
				chain_amyloid_layer[k] = fibril_stack_count
				fibril_stack_count += 1
				amyloid_prop_timer = 0
				break

func _reset_chain_nascent(k: int) -> void:
	var px := chain_px[k]; var py := chain_py[k]; var pz := chain_pz[k]
	var vx := chain_vxs[k]; var vy := chain_vys[k]; var vz := chain_vzs[k]
	var r := (chain_rng[k] + 31337) & 0x7FFFFFFF
	var x := -(n_res * 3600) / 2
	var y := 0
	var z := 0
	for i in range(n_res):
		r = (r * 1664525 + 1013904223) & 0x7FFFFFFF
		x += 3400
		y += ((r >> 16) % 1200) - 600 + int(cos(float(i) * 1.1) * 900.0)
		r = (r * 1664525 + 1013904223) & 0x7FFFFFFF
		z += ((r >> 16) % 1200) - 600 + int(sin(float(i) * 1.1) * 900.0)
		px[i] = x; py[i] = y; pz[i] = z
		vx[i] = 0; vy[i] = 0; vz[i] = 0
	chain_rng[k] = r
	chain_trap_age[k] = 0
	chain_extruded_len[k] = mini(4, n_res)
	chain_amyloid_layer[k] = -1
	chain_dock_blend[k] = 0.0

func _step_proteasome_and_ribosome() -> void:
	for k in range(ENSEMBLE_COUNT):
		var tgt := 1.0 if (k == whole_cell.proteasome_target_chain and whole_cell.proteasome_stage in [
			WholeCellCA.ProtStage.PROT_RECOGNIZING_UB,
			WholeCellCA.ProtStage.PROT_TRANSLOCATING
		]) else 0.0
		chain_prot_blend[k] = lerpf(chain_prot_blend[k], tgt, 0.14)
		if k >= 1 and chain_trapped[k]:
			chain_trap_age[k] += 1
		else:
			chain_trap_age[k] = 0

	# Co-translational ribosome N->C extrusion of nascent chains
	_ribo_ext_accum += whole_cell.ribosome_rate * 0.45
	if _ribo_ext_accum >= 1.0:
		var adv := int(_ribo_ext_accum)
		_ribo_ext_accum -= float(adv)
		for k in range(1, ENSEMBLE_COUNT):
			if chain_extruded_len[k] < n_res:
				chain_extruded_len[k] = mini(n_res, chain_extruded_len[k] + adv)

	# ATP-gated & oligomer-clogged 26S Proteasome turnover state machine
	var prot_speed := whole_cell.proteasome_rate * whole_cell.get_atp_prot_factor() * (1.0 - whole_cell.proteasome_clog_frac)
	_prot_tick_accum += prot_speed
	if _prot_tick_accum < 1.0:
		return
	var step_inc := int(_prot_tick_accum)
	_prot_tick_accum -= float(step_inc)
	whole_cell.proteasome_stage_ticks += step_inc

	match whole_cell.proteasome_stage:
		WholeCellCA.ProtStage.PROT_IDLE:
			var best_k := -1
			var best_age := 24
			for k in range(1, ENSEMBLE_COUNT):
				if k == chaperone_target_chain or (is_amyloid and chain_amyloid_layer[k] > 0):
					continue
				if chain_extruded_len[k] == n_res and chain_trap_age[k] > best_age:
					best_age = chain_trap_age[k]
					best_k = k
			if best_k != -1:
				whole_cell.proteasome_target_chain = best_k
				whole_cell.proteasome_stage = WholeCellCA.ProtStage.PROT_RECOGNIZING_UB
				whole_cell.proteasome_stage_ticks = 0
		WholeCellCA.ProtStage.PROT_RECOGNIZING_UB:
			if whole_cell.proteasome_stage_ticks >= 14:
				whole_cell.proteasome_stage = WholeCellCA.ProtStage.PROT_TRANSLOCATING
				whole_cell.proteasome_stage_ticks = 0
		WholeCellCA.ProtStage.PROT_TRANSLOCATING:
			if whole_cell.proteasome_stage_ticks >= 24:
				var tk := whole_cell.proteasome_target_chain
				whole_cell.proteasome_degraded_count += 1
				whole_cell.ribosome_synthesized_count += 1
				if tk >= 1 and tk < ENSEMBLE_COUNT:
					_reset_chain_nascent(tk)
				whole_cell.proteasome_stage = WholeCellCA.ProtStage.PROT_RECYCLING
				whole_cell.proteasome_stage_ticks = 0
		WholeCellCA.ProtStage.PROT_RECYCLING:
			if whole_cell.proteasome_stage_ticks >= 10:
				whole_cell.proteasome_target_chain = -1
				whole_cell.proteasome_stage = WholeCellCA.ProtStage.PROT_IDLE
				whole_cell.proteasome_stage_ticks = 0

func _step_chaperone_state_machine() -> void:
	for k in range(ENSEMBLE_COUNT):
		var tgt := 1.0 if (k == chaperone_target_chain and chaperone_stage in [
			ChaperoneStage.CHAP_CAPTURING,
			ChaperoneStage.CHAP_UNFOLDING_HYDROPHOBIC,
			ChaperoneStage.CHAP_REFOLDING_HYDROPHILIC
		]) else 0.0
		chain_chap_blend[k] = lerpf(chain_chap_blend[k], tgt, 0.14)

	if not chaperone_enabled:
		chaperone_stage = ChaperoneStage.CHAP_IDLE
		chaperone_target_chain = -1
		chaperone_lid_closed = lerpf(chaperone_lid_closed, 0.0, 0.15)
		chaperone_rescue_progress = 0.0
		return

	var chap_step := 1
	if whole_cell_enabled:
		var chap_speed := whole_cell.chaperone_rate * (whole_cell.get_atp_chap_factor() / 0.78)
		_chap_tick_accum += chap_speed
		chap_step = int(_chap_tick_accum)
		_chap_tick_accum -= float(chap_step)
	chaperone_stage_ticks += chap_step
	match chaperone_stage:
		ChaperoneStage.CHAP_IDLE:
			chaperone_lid_closed = lerpf(chaperone_lid_closed, 0.0, 0.15)
			chaperone_rescue_progress = 0.0
			if lattice.step_count > 12:
				var worst_k := -1
				var worst_q := 0.58
				for k in range(1, ENSEMBLE_COUNT):
					if is_amyloid and chain_amyloid_layer[k] > 0:
						continue
					if chain_q[k] < worst_q:
						worst_q = chain_q[k]
						worst_k = k
				if worst_k != -1:
					chaperone_target_chain = worst_k
					chaperone_stage = ChaperoneStage.CHAP_CAPTURING
					chaperone_stage_ticks = 0
		ChaperoneStage.CHAP_CAPTURING:
			chaperone_lid_closed = lerpf(chaperone_lid_closed, 0.25, 0.12)
			if chaperone_stage_ticks >= 18:
				chaperone_stage = ChaperoneStage.CHAP_UNFOLDING_HYDROPHOBIC
				chaperone_stage_ticks = 0
		ChaperoneStage.CHAP_UNFOLDING_HYDROPHOBIC:
			chaperone_lid_closed = lerpf(chaperone_lid_closed, 0.75, 0.15)
			chaperone_rescue_progress = float(chaperone_stage_ticks) / 24.0
			if chaperone_stage_ticks >= 24:
				chaperone_stage = ChaperoneStage.CHAP_REFOLDING_HYDROPHILIC
				chaperone_stage_ticks = 0
		ChaperoneStage.CHAP_REFOLDING_HYDROPHILIC:
			chaperone_lid_closed = lerpf(chaperone_lid_closed, 1.0, 0.20)
			chaperone_rescue_progress = float(chaperone_stage_ticks) / 60.0
			if chaperone_stage_ticks >= 60:
				rescues_count += 1
				chaperone_stage = ChaperoneStage.CHAP_EJECTING
				chaperone_stage_ticks = 0
		ChaperoneStage.CHAP_EJECTING:
			chaperone_lid_closed = lerpf(chaperone_lid_closed, 0.0, 0.22)
			if chaperone_stage_ticks >= 16:
				chaperone_target_chain = -1
				chaperone_stage = ChaperoneStage.CHAP_IDLE
				chaperone_stage_ticks = 0

func _step_single_chain(k: int, chap_unfold: bool, chap_refold: bool) -> void:
	var px := chain_px[k]; var py := chain_py[k]; var pz := chain_pz[k]
	var vx := chain_vxs[k]; var vy := chain_vys[k]; var vz := chain_vzs[k]
	var eff_n := chain_extruded_len[k] if (whole_cell_enabled and k < chain_extruded_len.size()) else n_res

	var fx := PackedInt32Array(); fx.resize(n_res)
	var fy := PackedInt32Array(); fy.resize(n_res)
	var fz := PackedInt32Array(); fz.resize(n_res)

	# 1. Backbone C_alpha - C_alpha bond (3.8 A) via FiberBrain LUT
	for i in range(eff_n - 1):
		var dx := px[i + 1] - px[i]; var dy := py[i + 1] - py[i]; var dz := pz[i + 1] - pz[i]
		var d := isqrt_int(dx * dx + dy * dy + dz * dz)
		if d > 20:
			var f_q7 := _query_brain_lut(d - BOND_LEN, 3)
			@warning_ignore("integer_division")
			var dfx := (dx * f_q7 * 14) / d
			@warning_ignore("integer_division")
			var dfy := (dy * f_q7 * 14) / d
			@warning_ignore("integer_division")
			var dfz := (dz * f_q7 * 14) / d
			fx[i] += dfx; fy[i] += dfy; fz[i] += dfz
			fx[i + 1] -= dfx; fy[i + 1] -= dfy; fz[i + 1] -= dfz

	var use_dn := de_novo_mode and contact_brain_loaded
	var active_angles := dn_angles13 if use_dn else angles13
	var active_chirals := dn_chirals if use_dn else chirals
	var active_ci := dn_contacts_i if use_dn else contacts_i
	var active_cj := dn_contacts_j if use_dn else contacts_j
	var active_cd := dn_contacts_d if use_dn else contacts_d

	# 2. Local 1-3 Bond-Angle Geometry (i, i+2) via FiberBrain LUT
	var a_cnt := mini(active_angles.size(), maxi(0, eff_n - 2))
	for i in range(a_cnt):
		var dx := px[i + 2] - px[i]; var dy := py[i + 2] - py[i]; var dz := pz[i + 2] - pz[i]
		var d := isqrt_int(dx * dx + dy * dy + dz * dz)
		if d > 20:
			var f_q7 := _query_brain_lut(d - active_angles[i], 2)
			var base_a := 12 if (sheets.size() > 0 and not is_amyloid) else 8
			var gain := 2 if chap_unfold else (14 if chap_refold else base_a)
			@warning_ignore("integer_division")
			var dfx := (dx * f_q7 * gain) / d
			@warning_ignore("integer_division")
			var dfy := (dy * f_q7 * gain) / d
			@warning_ignore("integer_division")
			var dfz := (dz * f_q7 * gain) / d
			fx[i] += dfx; fy[i] += dfy; fz[i] += dfz
			fx[i + 2] -= dfx; fy[i + 2] -= dfy; fz[i + 2] -= dfz

	# 3. Local Right-Handed Chiral Symmetry-Breaking (exact dV/dr_{i+3} = v1 x v2)
	var disordered_monomer := is_amyloid and chain_amyloid_layer[k] == -1
	if not chap_unfold and not disordered_monomer and not (thermal_stress >= 5 and k > 0):
		var ch_cnt := mini(active_chirals.size(), maxi(0, eff_n - 3))
		for i in range(ch_cnt):
			var v1x := (px[i + 1] - px[i]) >> 6; var v1y := (py[i + 1] - py[i]) >> 6; var v1z := (pz[i + 1] - pz[i]) >> 6
			var v2x := (px[i + 2] - px[i + 1]) >> 6; var v2y := (py[i + 2] - py[i + 1]) >> 6; var v2z := (pz[i + 2] - pz[i + 1]) >> 6
			var v3x := (px[i + 3] - px[i + 2]) >> 6; var v3y := (py[i + 3] - py[i + 2]) >> 6; var v3z := (pz[i + 3] - pz[i + 2]) >> 6
			var cx := (v1y * v2z - v1z * v2y) >> 5
			var cy := (v1z * v2x - v1x * v2z) >> 5
			var cz := (v1x * v2y - v1y * v2x) >> 5
			var vol := cx * v3x + cy * v3y + cz * v3z
			var tgt_vol := active_chirals[i]
			var sgn := 0
			if tgt_vol > 400 and vol < 2500:
				sgn = 1
			elif tgt_vol < -400 and vol > -2500:
				sgn = -1
			if sgn != 0:
				var strength := 1 if ((tgt_vol > 0 and vol > 0) or (tgt_vol < 0 and vol < 0)) else 3
				var p_ch := clampi(cx * sgn * strength, -150, 150)
				var p_cy := clampi(cy * sgn * strength, -150, 150)
				var p_cz := clampi(cz * sgn * strength, -150, 150)
				fx[i + 3] += p_ch; fy[i + 3] += p_cy; fz[i + 3] += p_cz
				fx[i + 2] -= p_ch; fy[i + 2] -= p_cy; fz[i + 2] -= p_cz

	# 4. Native or Sequence-Predicted Contact Funnel via FiberBrain LUT
	var stressed := (disordered_monomer or thermal_stress >= 5 or prion_seed) and not chap_refold and not (is_amyloid and chain_amyloid_layer[k] >= 0)
	var funnel_bucket := 3 if chap_refold else (0 if stressed else 2)
	var native_mult := 6 if (is_amyloid and active_ci.size() > 140) else 12
	var funnel_mult := 20 if chap_refold else (0 if chap_unfold else (0 if (stressed and k > 0) else (2 if stressed else native_mult)))
	var num_c := active_ci.size()
	if funnel_mult > 0:
		for c in range(num_c):
			var ci := active_ci[c]; var cj := active_cj[c]
			if cj >= eff_n:
				continue
			var dx := px[cj] - px[ci]; var dy := py[cj] - py[ci]; var dz := pz[cj] - pz[ci]
			var d := isqrt_int(dx * dx + dy * dy + dz * dz)
			if d > 20:
				var q_mod := 64 + (lattice.get_amp_x(QuantumLattice.PROTEIN_BASE + 320 + ((k * 37 + c) % 1000)) >> 3)
				var f_q7 := _query_brain_lut(d - active_cd[c], funnel_bucket)
				var denom := d * 64
				var scale_f := f_q7 * funnel_mult * q_mod
				@warning_ignore("integer_division")
				var dfx := (dx * scale_f) / denom
				@warning_ignore("integer_division")
				var dfy := (dy * scale_f) / denom
				@warning_ignore("integer_division")
				var dfz := (dz * scale_f) / denom
				fx[ci] += dfx; fy[ci] += dfy; fz[ci] += dfz
				fx[cj] -= dfx; fy[cj] -= dfy; fz[cj] -= dfz

	# 5. Chaperone ATP unfolding pull (radial expansion inside cage to break misfolded kinetic traps)
	if chap_unfold:
		for i in range(n_res):
			fx[i] += (px[i] >> 6) + (i - n_res / 2) * 12
			fy[i] += py[i] >> 6
			fz[i] += pz[i] >> 6

	# 6. Steric Excluded Volume + Non-native Hydrophobic Kinetic Traps under Stress/Prion
	var trap_list := []
	for i in range(eff_n):
		for j in range(i + 2, eff_n):
			var dx := px[j] - px[i]; var dy := py[j] - py[i]; var dz := pz[j] - pz[i]
			var d2 := dx * dx + dy * dy + dz * dz
			if d2 < STERIC_MIN * STERIC_MIN and d2 > 400:
				var d := isqrt_int(d2)
				var push := (STERIC_MIN - d) * 3
				@warning_ignore("integer_division")
				var dfx := (dx * push) / d
				@warning_ignore("integer_division")
				var dfy := (dy * push) / d
				@warning_ignore("integer_division")
				var dfz := (dz * push) / d
				fx[i] -= dfx; fy[i] -= dfy; fz[i] -= dfz
				fx[j] += dfx; fy[j] += dfy; fz[j] += dfz
			elif stressed and not chap_unfold and j > i + 4:
				# Non-native hydrophobic tangle locking chains in kinetic trap
				if hydro[i] > 1400 and hydro[j] > 1400 and d2 > 4200 * 4200 and d2 < 14000 * 14000:
					var d := isqrt_int(d2)
					var pull := 320 if prion_seed else 190
					@warning_ignore("integer_division")
					var dfx := (dx * pull) / d
					@warning_ignore("integer_division")
					var dfy := (dy * pull) / d
					@warning_ignore("integer_division")
					var dfz := (dz * pull) / d
					fx[i] += dfx; fy[i] += dfy; fz[i] += dfz
					fx[j] -= dfx; fy[j] -= dfy; fz[j] -= dfz
					if trap_list.size() < 14 and d < 7500:
						trap_list.append([i, j])
	chain_trap_pairs[k] = trap_list

	# 7. Integer Velocity & Position Integration + Origin Recentering
	var r := chain_rng[k] & 0x7FFFFFFF
	var noise_amp := (thermal_stress * 32 if stressed else 10) + (75 if chap_unfold else 0)
	for i in range(eff_n):
		r = (r * 1664525 + 1013904223) & 0x7FFFFFFF
		var nx := ((r >> 16) % (noise_amp * 2 + 1)) - noise_amp
		r = (r * 1664525 + 1013904223) & 0x7FFFFFFF
		var ny := ((r >> 16) % (noise_amp * 2 + 1)) - noise_amp
		r = (r * 1664525 + 1013904223) & 0x7FFFFFFF
		var nz := ((r >> 16) % (noise_amp * 2 + 1)) - noise_amp

		vx[i] = clampi(((vx[i] * 6) >> 3) + fx[i] + nx, -650, 650)
		vy[i] = clampi(((vy[i] * 6) >> 3) + fy[i] + ny, -650, 650)
		vz[i] = clampi(((vz[i] * 6) >> 3) + fz[i] + nz, -650, 650)
		px[i] += vx[i]; py[i] += vy[i]; pz[i] += vz[i]
	for i in range(eff_n, n_res):
		px[i] = px[eff_n - 1]; py[i] = py[eff_n - 1]; pz[i] = pz[eff_n - 1]
		vx[i] = 0; vy[i] = 0; vz[i] = 0
	chain_rng[k] = r

	var cx := 0; var cy := 0; var cz := 0
	for i in range(n_res):
		cx += px[i]; cy += py[i]; cz += pz[i]
	@warning_ignore("integer_division")
	cx /= n_res; cy /= n_res; cz /= n_res
	for i in range(n_res):
		px[i] -= cx; py[i] -= cy; pz[i] -= cz

func _update_metrics() -> void:
	var nat := 0
	var trap := 0
	for k in range(ENSEMBLE_COUNT):
		var px := chain_px[k]; var py := chain_py[k]; var pz := chain_pz[k]
		var sum_r2 := 0.0
		for i in range(n_res):
			var fx := float(px[i]) / float(SCALE)
			var fy := float(py[i]) / float(SCALE)
			var fz := float(pz[i]) / float(SCALE)
			sum_r2 += fx * fx + fy * fy + fz * fz
		chain_rg[k] = sqrt(sum_r2 / float(n_res))

		var formed := 0
		var num_c := contacts_i.size()
		for c in range(num_c):
			var ci := contacts_i[c]; var cj := contacts_j[c]
			var dx := float(px[cj] - px[ci])
			var dy := float(py[cj] - py[ci])
			var dz := float(pz[cj] - pz[ci])
			var d := sqrt(dx * dx + dy * dy + dz * dz)
			if d <= float(contacts_d[c]) * 1.25:
				formed += 1
		var q := float(formed) / float(maxi(1, num_c))
		chain_q[k] = q
		chain_trapped[k] = q < 0.58
		if q >= 0.80:
			nat += 1
		elif q < 0.58:
			trap += 1

	native_pct = 100.0 * float(nat) / float(ENSEMBLE_COUNT)
	trapped_pct = 100.0 * float(trap) / float(ENSEMBLE_COUNT)
	hero_rg = chain_rg[0]
	hero_q = chain_q[0]
	hero_rmsd = compute_kabsch_rmsd(0, lattice.step_count % 20 == 0)
	if is_amyloid:
		for k in range(1, ENSEMBLE_COUNT):
			if chain_amyloid_layer[k] > 0:
				compute_kabsch_rmsd(k, lattice.step_count % 20 == 0)

func get_chain_pos(k: int, i: int) -> Vector3:
	return Vector3(
		float(chain_px[k][i]) / float(SCALE),
		float(chain_py[k][i]) / float(SCALE),
		float(chain_pz[k][i]) / float(SCALE)
	)

func get_chaperone_stage_name() -> String:
	match chaperone_stage:
		ChaperoneStage.CHAP_IDLE: return "IDLE (Scanning)"
		ChaperoneStage.CHAP_CAPTURING: return "CAPTURING Chain #%d" % chaperone_target_chain
		ChaperoneStage.CHAP_UNFOLDING_HYDROPHOBIC: return "ATP UNFOLD (Hydrophobic)"
		ChaperoneStage.CHAP_REFOLDING_HYDROPHILIC: return "REFOLDING (Hydrophilic)"
		ChaperoneStage.CHAP_EJECTING: return "EJECTING Native Chain"
	return "IDLE"

## Exact global optimal 3D rotation via Horn's 4x4 quaternion eigensolver (Jacobi)
func compute_kabsch_rmsd(k: int, full_search: bool = true) -> float:
	var p_pts: Array[Vector3] = []
	var q_pts: Array[Vector3] = []
	var cp := Vector3.ZERO
	var cq := Vector3.ZERO
	for i in range(n_res):
		var pv := get_chain_pos(k, i)
		var qv := target_coords[i]
		p_pts.append(pv); q_pts.append(qv)
		cp += pv; cq += qv
	cp /= float(n_res); cq /= float(n_res)
	for i in range(n_res):
		p_pts[i] -= cp; q_pts[i] -= cq

	# Cross-covariance matrix S = sum p_i q_i^T
	var sxx := 0.0; var sxy := 0.0; var sxz := 0.0
	var syx := 0.0; var syy := 0.0; var syz := 0.0
	var szx := 0.0; var szy := 0.0; var szz := 0.0
	for i in range(n_res):
		var p := p_pts[i]; var q := q_pts[i]
		sxx += p.x * q.x; sxy += p.x * q.y; sxz += p.x * q.z
		syx += p.y * q.x; syy += p.y * q.y; syz += p.y * q.z
		szx += p.z * q.x; szy += p.z * q.y; szz += p.z * q.z

	# Horn's symmetric 4x4 key matrix K (flattened 16 floats)
	var K := PackedFloat64Array()
	K.resize(16)
	K[0]  = sxx + syy + szz; K[1]  = syz - szy;       K[2]  = szx - sxz;       K[3]  = sxy - syx
	K[4]  = K[1];            K[5]  = sxx - syy - szz; K[6]  = sxy + syx;       K[7]  = szx + sxz
	K[8]  = K[2];            K[9]  = K[6];            K[10] = -sxx + syy - szz; K[11] = syz + szy
	K[12] = K[3];            K[13] = K[7];            K[14] = K[11];           K[15] = -sxx - syy + szz

	# 4x4 Jacobi eigenvectors V (start as identity)
	var V := PackedFloat64Array([1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1])
	var sweeps := 12 if full_search else 6
	for _sw in range(sweeps):
		for p_i in range(3):
			for q_i in range(p_i + 1, 4):
				var g := K[p_i * 4 + q_i]
				if absf(g) < 1e-9:
					continue
				var tau := (K[q_i * 4 + q_i] - K[p_i * 4 + p_i]) / (2.0 * g)
				var t := (1.0 if tau >= 0.0 else -1.0) / (absf(tau) + sqrt(1.0 + tau * tau))
				var c := 1.0 / sqrt(1.0 + t * t)
				var s := t * c
				var app := K[p_i * 4 + p_i]; var aqq := K[q_i * 4 + q_i]
				K[p_i * 4 + p_i] = app - t * g
				K[q_i * 4 + q_i] = aqq + t * g
				K[p_i * 4 + q_i] = 0.0; K[q_i * 4 + p_i] = 0.0
				for r in range(4):
					if r != p_i and r != q_i:
						var arp := K[r * 4 + p_i]; var arq := K[r * 4 + q_i]
						K[r * 4 + p_i] = c * arp - s * arq; K[p_i * 4 + r] = K[r * 4 + p_i]
						K[r * 4 + q_i] = s * arp + c * arq; K[q_i * 4 + r] = K[r * 4 + q_i]
					var vrp := V[r * 4 + p_i]; var vrq := V[r * 4 + q_i]
					V[r * 4 + p_i] = c * vrp - s * vrq
					V[r * 4 + q_i] = s * vrp + c * vrq

	var best_col := 0
	var best_eig := K[0]
	for col in range(1, 4):
		if K[col * 4 + col] > best_eig:
			best_eig = K[col * 4 + col]
			best_col = col

	var quat := Quaternion(V[4 + best_col], V[8 + best_col], V[12 + best_col], V[best_col]).normalized()
	var rot := Basis(quat)
	if k == 0:
		hero_align_basis = rot
	if k < chain_align_basis.size():
		chain_align_basis[k] = rot
	var sum_d2 := 0.0
	for i in range(n_res):
		sum_d2 += ((rot * p_pts[i]) - q_pts[i]).length_squared()
	return sqrt(sum_d2 / float(n_res))
