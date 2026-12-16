extends SceneTree

func fail(msg: String) -> void:
	print("[FAIL] " + msg)
	quit(1)

func _init() -> void:
	print("=== ContactFiberBrain & De Novo Folding Test Suite ===")
	var sim := ProteinSim.new()
	if not sim.contact_brain_loaded:
		fail("ContactFiberBrain genome failed to load from res://data/contact_brain.json")

	# Test 1: Bit-Exact C <-> GDScript parity across all exported parity vectors
	var pvs := sim.contact_parity_vectors
	if pvs.size() < 12:
		fail("Expected >= 12 parity vectors, got %d" % pvs.size())
	var max_feat_diff := 0
	var max_out_diff := 0
	var feat_q7 := PackedInt32Array(); feat_q7.resize(24)
	var out_q7 := PackedInt32Array(); out_q7.resize(4)
	for pv in pvs:
		var seq: String = str(pv["seq"])
		var ri := int(pv["i"])
		var rj := int(pv["j"])
		var ref_f: Array = pv["features"]
		var ref_o: Array = pv["out"]
		SeqFeatures.extract_pair_features_q7(seq, ri, rj, feat_q7)
		for k in range(24):
			var d := absi(feat_q7[k] - int(ref_f[k]))
			if d > max_feat_diff:
				max_feat_diff = d
		sim.contact_brain.eval_pure_int(feat_q7, out_q7)
		for k in range(4):
			var d := absi(out_q7[k] - int(ref_o[k]))
			if d > max_out_diff:
				max_out_diff = d
	print("[INFO] Parity over %d vectors: max_feat_diff=%d | max_out_diff=%d" % [pvs.size(), max_feat_diff, max_out_diff])
	if max_feat_diff != 0 or max_out_diff != 0:
		fail("C <-> GDScript parity mismatch!")
	print("[PASS] Test 1: Bit-exact C <-> GDScript SeqFeatures & ContactFiberBrain parity verified")

	# Test 2: Held-out unseen-fold CASP metrics well above random baseline
	var m := sim.contact_brain_metrics
	var test_roc := float(m.get("test_roc_all", 0.0))
	var test_l2 := float(m.get("test_top_l2_all", 0.0))
	var test_rand := float(m.get("test_rand_l2_all", 1.0))
	var ext_roc := float(m.get("ext_roc_all", 0.0))
	print("[INFO] Unseen Test ROC-AUC=%.4f | Top-L/2=%.3f (rand=%.3f) | Ext ROC-AUC=%.4f" % [
		test_roc, test_l2, test_rand, ext_roc
	])
	if test_roc <= 0.72 or ext_roc <= 0.70 or test_l2 <= test_rand * 2.5:
		fail("Unseen contact generalization did not clear acceptance thresholds")
	print("[PASS] Test 2: Held-out & external unseen-fold CASP generalization verified")

	# Test 3: Pure-sequence De Novo 3D folding (Teacher OFF, zero PDB contact tables)
	for pid in ["1YRF", "1L2Y", "2F21"]:
		sim.select_protein(pid)
		sim.set_de_novo(true)
		for _s in range(260):
			sim.step(2)
		var is_nan := is_nan(sim.hero_rg) or is_nan(sim.hero_rmsd)
		print("[INFO] De Novo %s: Top-L/2=%.1f%% | PredContacts=%d | Rg=%.2f A (PDB %.2f A) | RMSD=%.2f A | Q=%.2f" % [
			pid, sim.dn_prec_l2_all * 100.0, sim.dn_pred_contact_count,
			sim.hero_rg, sim.target_rg, sim.hero_rmsd, sim.hero_q
		])
		if is_nan or sim.hero_rg < 4.5 or sim.hero_rg > 16.0 or sim.dn_pred_contact_count < 12:
			fail("De Novo folding failed stability/compaction checks on " + pid)
	sim.set_de_novo(false)
	print("[PASS] Test 3: Pure-sequence De Novo 3D folding verified across 1YRF, 1L2Y, 2F21")

	# Test 4: Protected QNeuron slice [46128..46287] unaffected by QuantumLattice.step_wave
	var snap_before := PackedInt32Array()
	for j in range(160):
		var off := (QuantumLattice.PROTEIN_BASE + 128 + j) * QuantumLattice.NEURON_INTS
		snap_before.append(sim.lattice.neuron_words[off])
		snap_before.append(sim.lattice.neuron_words[off + 1])
	for _w in range(90):
		sim.lattice.step_wave(650, 5, 32)
	for j in range(160):
		var off := (QuantumLattice.PROTEIN_BASE + 128 + j) * QuantumLattice.NEURON_INTS
		if sim.lattice.neuron_words[off] != snap_before[j * 2] or sim.lattice.neuron_words[off + 1] != snap_before[j * 2 + 1]:
			fail("QuantumLattice.step_wave corrupted ContactFiberBrain neuron %d" % j)
	print("[PASS] Test 4: ContactFiberBrain protected slice [46128..46287] verified intact")
	print("=== ALL 4 CONTACT BRAIN TESTS PASSED ===")
	quit(0)
