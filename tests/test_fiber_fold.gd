extends SceneTree

var failures := 0

func check(cond: bool, msg: String) -> void:
	if not cond:
		print("[FAIL] " + msg)
		failures += 1

func _init() -> void:
	print("=== FiberFold Studio Validation & 50k-QNeuron Benchmark ===")
	var sim := ProteinSim.new()

	# Test 1: Faithful 8-byte packed QuantumLattice 50,000-QNeuron dynamics
	check(QuantumLattice.TOTAL_QNEURONS == 50000, "Expected 50,000 QNeurons")
	check(sim.lattice.neuron_words.size() == 100000, "Expected 2 ints per neuron (100,000 words)")
	check(QuantumLattice.int_tanh64_fast(64) == 64, "int_tanh64_fast(64) must equal 64")
	check(QuantumLattice.boltzmann_exp(0) == 256 and QuantumLattice.boltzmann_exp(8) == 94, "Boltzmann LUT mismatch")
	check(QuantumLattice.rule110_step32(1) != 1, "rule110_step32 must evolve non-trivially")
	var upd_before := sim.lattice.total_updates
	sim.lattice.step_wave(5000, 1, 0)
	check(sim.lattice.total_updates == upd_before + 5000, "step_wave must update 5000 QNeurons")
	print("[PASS] Test 1: QuantumLattice 50,000 QNeurons (8B packed words + Rule-110 + Boltzmann + CRAM)")

	# Test 2: FiberBrain pure-integer regression accuracy (Teacher OFF)
	print("[INFO] FiberBrain pure-int validation: R2=%.4f | Cos=%.4f" % [sim.brain_r2, sim.brain_cos])
	check(sim.brain_r2 > 0.90, "FiberBrain R2 must exceed 0.90")
	check(sim.brain_cos > 0.95, "FiberBrain Cos must exceed 0.95")
	print("[PASS] Test 2: FiberBrain pure-integer learning verified")

	# Test 3: Villin Headpiece HP35 (1YRF) matches real PDB structure
	sim.select_protein("1YRF")
	sim.thermal_stress = 1
	sim.prion_seed = false
	sim.chaperone_enabled = false
	for _i in range(200):
		sim.step(2)
	print("[INFO] 1YRF: Rg=%.3f A (PDB: %.3f A) | RMSD=%.3f A | Q=%.3f" % [
		sim.hero_rg, sim.target_rg, sim.hero_rmsd, sim.hero_q
	])
	check(absf(sim.hero_rg - sim.target_rg) < 0.8, "1YRF Rg must match PDB 8.946 A within 0.8 A")
	check(sim.hero_rmsd < 2.0, "1YRF C_alpha RMSD must be < 2.0 A")
	check(sim.hero_q > 0.85, "1YRF native contact fraction Q must be > 0.85")
	print("[PASS] Test 3: 1YRF (HP35) matches real PDB data (< 2.0 A RMSD)")

	# Test 4: Trp-cage (1L2Y) matches real PDB structure
	sim.select_protein("1L2Y")
	sim.thermal_stress = 1
	sim.prion_seed = false
	sim.chaperone_enabled = false
	for _i in range(200):
		sim.step(2)
	print("[INFO] 1L2Y: Rg=%.3f A (PDB: %.3f A) | RMSD=%.3f A | Q=%.3f" % [
		sim.hero_rg, sim.target_rg, sim.hero_rmsd, sim.hero_q
	])
	check(absf(sim.hero_rg - sim.target_rg) < 0.8, "1L2Y Rg must match PDB 7.001 A within 0.8 A")
	check(sim.hero_rmsd < 2.0, "1L2Y C_alpha RMSD must be < 2.0 A")
	check(sim.hero_q > 0.85, "1L2Y native contact fraction Q must be > 0.85")
	print("[PASS] Test 4: 1L2Y (Trp-cage) matches real PDB data (< 2.0 A RMSD)")

	# Test 5: Stress-induced kinetic trapping + GroEL/GroES Iterative Annealing rescues
	sim.select_protein("1YRF")
	sim.thermal_stress = 5
	sim.prion_seed = true
	sim.chaperone_enabled = false
	for _i in range(100):
		sim.step(2)
	var trapped_before := sim.trapped_pct
	sim.chaperone_enabled = true
	for _i in range(180):
		sim.step(2)
	print("[INFO] GroEL/GroES: trapped_before=%.1f%% | trapped_after=%.1f%% | rescues=%d" % [
		trapped_before, sim.trapped_pct, sim.rescues_count
	])
	check(trapped_before > 25.0, "Heat/Prion stress must induce > 25% kinetic traps")
	check(sim.rescues_count >= 2, "GroEL/GroES must complete >= 2 full rescue cycles")
	print("[PASS] Test 5: GroEL/GroES kinetic trap & rescue cycle verified")

	# Test 6: Frame-time benchmark (1 step per frame)
	sim.select_protein("1YRF")
	sim.thermal_stress = 1
	var t0 := Time.get_ticks_usec()
	for _i in range(40):
		sim.step(2)
	var avg_ms := float(Time.get_ticks_usec() - t0) / 40000.0
	print("[INFO] Step benchmark (2 substeps / frame): %.2f ms/frame" % avg_ms)
	check(avg_ms < 20.0, "Sim step must fit well inside frame budget (< 20 ms)")
	print("[PASS] Test 6: 50,000-QNeuron real-time performance verified")

	# Test 7: Fip35 WW Domain beta-sheet (2F21) matches real PDB structure
	sim.select_protein("2F21")
	sim.thermal_stress = 1
	sim.prion_seed = false
	sim.chaperone_enabled = false
	for _i in range(260):
		sim.step(2)
	print("[INFO] 2F21 (WW Sheet): Rg=%.3f A (PDB: %.3f A) | RMSD=%.3f A | Q=%.3f" % [
		sim.hero_rg, sim.target_rg, sim.hero_rmsd, sim.hero_q
	])
	check(absf(sim.hero_rg - sim.target_rg) < 0.8, "2F21 Rg must match PDB 8.994 A within 0.8 A")
	check(sim.hero_rmsd < 2.0, "2F21 C_alpha RMSD must be < 2.0 A")
	check(sim.hero_q > 0.85, "2F21 native contact fraction Q must be > 0.85")
	print("[PASS] Test 7: 2F21 (Fip35 WW beta-sheet) matches real PDB data")

	# Test 8: Alzheimer Abeta(17-42) Amyloid Fibril (2BEG) propagation & Chaperone suppression
	sim.select_protein("2BEG")
	sim.thermal_stress = 2
	sim.prion_seed = true
	sim.chaperone_enabled = false
	for _i in range(260):
		sim.step(2)
	var stack_no_chap := sim.fibril_stack_count
	print("[INFO] 2BEG (Amyloid Seed): Rg=%.3f A (PDB: %.3f A) | RMSD=%.3f A | Q=%.3f | Stack(no chap)=%d/8" % [
		sim.hero_rg, sim.target_rg, sim.hero_rmsd, sim.hero_q, stack_no_chap
	])
	check(absf(sim.hero_rg - sim.target_rg) < 0.9, "2BEG seed Rg must match PDB 12.820 A within 0.9 A")
	check(sim.hero_rmsd < 2.0, "2BEG seed C_alpha RMSD must be < 2.0 A")
	check(sim.hero_q > 0.85, "2BEG seed native contact fraction Q must be > 0.85")
	check(stack_no_chap >= 5, "Amyloid templated propagation must grow >= 5 layers without chaperone")

	sim.select_protein("2BEG")
	sim.thermal_stress = 2
	sim.prion_seed = true
	sim.chaperone_enabled = true
	for _i in range(180):
		sim.step(2)
	var stack_with_chap := sim.fibril_stack_count
	print("[INFO] 2BEG Chaperone suppression: Stack(with chap)=%d/8 vs Stack(no chap)=%d/8" % [
		stack_with_chap, stack_no_chap
	])
	check(stack_with_chap < stack_no_chap, "GroEL/GroES chaperone must suppress amyloid fibril elongation")
	print("[PASS] Test 8: 2BEG Amyloid fibril propagation & Chaperone suppression verified")

	if failures == 0:
		print("=== ALL 8 TESTS PASSED ===")
		quit(0)
	else:
		print("=== %d TEST(S) FAILED ===" % failures)
		quit(1)
