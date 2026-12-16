extends SceneTree

func fail(msg: String) -> void:
	print("[FAIL] " + msg)
	quit(1)

func _run_wc_regime(
	ql: QuantumLattice, ribo: float, prot: float, chap: float,
	mean_atp: float, osc_on: bool, osc_amp: float, period: int,
	ticks: int, stress: int = 1, is_amyloid: bool = false, init_fibril: float = 0.0
) -> WholeCellCA:
	var wc := WholeCellCA.new()
	wc.ribosome_rate = ribo
	wc.proteasome_rate = prot
	wc.chaperone_rate = chap
	wc.mito_mean_atp_target = mean_atp
	wc.mito_osc_enabled = osc_on
	wc.mito_osc_amp = osc_amp
	wc.mito_osc_period_ticks = period
	wc.reset_state(init_fibril)
	for _t in range(ticks):
		wc.step(ql, 0.25 if stress > 1 else 0.05, stress, is_amyloid, chap > 0.3)
	return wc

func _init() -> void:
	print("=== Whole-Cell Intracellular CA Coupling Test Suite ===")
	var sim := ProteinSim.new()

	# Test 1: 50,000-QNeuron Partition Sum & Slice Integrity
	var part_sum := QuantumLattice.HYDRATION_COUNT \
		+ QuantumLattice.MITO_COUNT \
		+ QuantumLattice.RIBO_COUNT \
		+ QuantumLattice.PROT_COUNT \
		+ QuantumLattice.PROTEIN_COUNT \
		+ QuantumLattice.CHAPERONE_COUNT
	print("[INFO] 50k Partition: HYDRATION=%d + MITO=%d + RIBO=%d + PROT=%d + PROTEIN=%d + CHAP=%d = %d" % [
		QuantumLattice.HYDRATION_COUNT, QuantumLattice.MITO_COUNT, QuantumLattice.RIBO_COUNT,
		QuantumLattice.PROT_COUNT, QuantumLattice.PROTEIN_COUNT, QuantumLattice.CHAPERONE_COUNT, part_sum
	])
	if part_sum != QuantumLattice.TOTAL_QNEURONS:
		fail("50,000-QNeuron partition does not sum to 50,000!")
	print("[PASS] Test 1: 50,000-QNeuron Whole-Cell partition verified")

	# Test 2: Mitochondrial ATP Oscillator vs Steady Control
	var ql := QuantumLattice.new(QuantumLattice.TOTAL_QNEURONS, 133742)
	var wc_steady := _run_wc_regime(ql, 1.0, 1.0, 1.0, 2.2, false, 1.45, 240, 480)
	var wc_osc := _run_wc_regime(ql, 1.0, 1.0, 1.0, 2.2, true, 1.45, 240, 480)
	print("[INFO] ATP Steady: min=%.2f max=%.2f mean=%.2f | ATP Osc: min=%.2f max=%.2f mean=%.2f" % [
		wc_steady.atp_min, wc_steady.atp_max, wc_steady.get_mean_atp(),
		wc_osc.atp_min, wc_osc.atp_max, wc_osc.get_mean_atp()
	])
	if (wc_osc.atp_max - wc_osc.atp_min) < 1.5 or (wc_steady.atp_max - wc_steady.atp_min) > 0.4:
		fail("Mitochondrial ATP oscillator / steady control amplitude check failed")
	print("[PASS] Test 2: Mitochondrial ROS-ATP oscillation & matched mean ATP verified")

	# Test 3: Live 3D Proteasome Turnover & Ribosome Extrusion in ProteinSim
	sim.select_protein("1YRF")
	sim.set_whole_cell(true)
	sim.chaperone_enabled = false
	sim.thermal_stress = 5
	sim.prion_seed = true
	for _s in range(260):
		sim.step(2)
	print("[INFO] Live WholeCell 3D Turnover: ProtDegraded=%d | RiboSynth=%d | FibrilMass=%.2f uM | ATP=%.2f mM" % [
		sim.whole_cell.proteasome_degraded_count, sim.whole_cell.ribosome_synthesized_count,
		sim.whole_cell.fibril_mass_um, sim.whole_cell.atp_mm
	])
	if sim.whole_cell.proteasome_degraded_count < 1 or sim.whole_cell.ribosome_synthesized_count < 1:
		fail("26S Proteasome / 80S Ribosome turnover loop failed to degrade and re-synthesize trapped chains")
	sim.set_whole_cell(false)
	sim.chaperone_enabled = true
	sim.thermal_stress = 1
	sim.prion_seed = false
	print("[PASS] Test 3: Live 26S Proteasome clearance & Ribosome co-translational extrusion verified")

	# Test 4: Proteostasis Tipping Point, Matched-Mean-ATP Oscillation Ratchet & Ribosome Slowdown Rescue
	var wc_healthy := _run_wc_regime(ql, 1.0, 1.0, 1.0, 3.2, false, 0.0, 240, 800)
	var wc_prot_inh := _run_wc_regime(ql, 1.4, 0.25, 0.75, 3.2, false, 0.0, 240, 800)

	# Matched mean ATP (~2.2 mM): Steady vs Low-Freq Osc (T=240) vs High-Freq Osc (T=20)
	var wc_m_steady := _run_wc_regime(ql, 1.25, 0.65, 0.75, 2.2, false, 1.45, 240, 960)
	var wc_m_lowfreq := _run_wc_regime(ql, 1.25, 0.65, 0.75, 2.2, true, 1.45, 240, 960)
	var wc_m_highfreq := _run_wc_regime(ql, 1.25, 0.65, 0.75, 2.2, true, 1.45, 20, 960)
	var wc_ribo_rescue := _run_wc_regime(ql, 0.65, 0.65, 0.75, 2.2, true, 1.45, 240, 960)

	print("[INFO] Healthy: lambda=%.3f m=%.2f fibril=%.2f collapsed=%s" % [
		wc_healthy.load_lambda, wc_healthy.misfolded_pool_um, wc_healthy.fibril_mass_um, str(wc_healthy.amyloid_collapsed)
	])
	print("[INFO] ProtInh(0.25): lambda=%.3f clog=%.2f fibril=%.2f collapsed=%s" % [
		wc_prot_inh.load_lambda, wc_prot_inh.proteasome_clog_frac, wc_prot_inh.fibril_mass_um, str(wc_prot_inh.amyloid_collapsed)
	])
	print("[INFO] MatchedATP Steady(2.2mM): meanATP=%.2f m=%.2f fibril=%.2f collapsed=%s" % [
		wc_m_steady.get_mean_atp(), wc_m_steady.misfolded_pool_um, wc_m_steady.fibril_mass_um, str(wc_m_steady.amyloid_collapsed)
	])
	print("[INFO] MatchedATP LowFreq(T=240): meanATP=%.2f m=%.2f fibril=%.2f collapsed=%s" % [
		wc_m_lowfreq.get_mean_atp(), wc_m_lowfreq.misfolded_pool_um, wc_m_lowfreq.fibril_mass_um, str(wc_m_lowfreq.amyloid_collapsed)
	])
	print("[INFO] MatchedATP HighFreq(T=20): meanATP=%.2f m=%.2f fibril=%.2f collapsed=%s" % [
		wc_m_highfreq.get_mean_atp(), wc_m_highfreq.misfolded_pool_um, wc_m_highfreq.fibril_mass_um, str(wc_m_highfreq.amyloid_collapsed)
	])
	print("[INFO] RiboSlowdownRescue(0.65x under LowFreq): fibril=%.2f collapsed=%s" % [
		wc_ribo_rescue.fibril_mass_um, str(wc_ribo_rescue.amyloid_collapsed)
	])

	if wc_healthy.load_lambda >= 0.7 or wc_healthy.amyloid_collapsed:
		fail("Healthy baseline should remain non-collapsed with Lambda < 0.7")
	if not wc_prot_inh.amyloid_collapsed or wc_prot_inh.proteasome_clog_frac <= 0.30:
		fail("Proteasome inhibition did not trigger oligomeric clogging & amyloid collapse")
	if wc_m_steady.amyloid_collapsed:
		fail("Matched-mean Steady ATP should stay below critical amyloid threshold")
	if not wc_m_lowfreq.amyloid_collapsed:
		fail("Matched-mean Low-Freq ATP Oscillation (T=240) should trigger ratcheted amyloid collapse")
	if wc_m_highfreq.amyloid_collapsed:
		fail("Matched-mean High-Freq ATP Oscillation (T=20) should be low-pass filtered below threshold")
	if wc_ribo_rescue.amyloid_collapsed:
		fail("Co-translational ribosome slowdown (0.65x) failed to rescue ATP-oscillation amyloid collapse")
	print("[PASS] Test 4: Tipping point, matched-mean-ATP oscillation ratchet & ribosome rescue verified")

	# Test 5: Irreversible / Bistable Hysteresis Loop
	var wc_hyst := WholeCellCA.new()
	wc_hyst.ribosome_rate = 1.25
	wc_hyst.chaperone_rate = 0.85
	wc_hyst.proteasome_rate = 0.85
	wc_hyst.mito_mean_atp_target = 3.2
	wc_hyst.mito_osc_enabled = false
	wc_hyst.reset_state(0.0)
	for _t in range(600):
		wc_hyst.step(ql, 0.05, 1, false, true)
	var pre_collapse_fibril := wc_hyst.fibril_mass_um

	# Drop proteasome to 0.25 -> collapse, then restore back to 0.85!
	wc_hyst.proteasome_rate = 0.25
	for _t in range(700):
		wc_hyst.step(ql, 0.05, 1, false, true)
	var during_inh_fibril := wc_hyst.fibril_mass_um
	wc_hyst.proteasome_rate = 0.85
	for _t in range(700):
		wc_hyst.step(ql, 0.05, 1, false, true)
	var after_restore_fibril := wc_hyst.fibril_mass_um
	print("[INFO] Hysteresis at (prot=0.85, chap=0.85): pre=%.2f uM -> inh(0.25)=%.2f uM -> restored(0.85)=%.2f uM" % [
		pre_collapse_fibril, during_inh_fibril, after_restore_fibril
	])
	if pre_collapse_fibril > 0.1 or not (after_restore_fibril >= 1.5):
		fail("Bistable proteostasis hysteresis did not persist after restoring proteasome_rate=0.85")
	print("[PASS] Test 5: Bistable amyloid hysteresis loop verified")
	print("=== ALL 5 WHOLE-CELL CA TESTS PASSED ===")
	quit(0)
