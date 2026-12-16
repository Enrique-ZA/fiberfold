extends SceneTree

## Quantitative Whole-Cell CA Phase-Diagram Sweep
## Generates data/whole_cell_phase_data.json measuring:
##   1. 6x6 Chaperone x Proteasome Amyloid Nucleation Phase Boundary
##   2. Bistable Hysteresis Sweep (Proteasome 1.5 -> 0.20 vs 0.20 -> 1.80)
##   3. Matched-Mean-ATP (~2.2 mM) Oscillation Period Sweep (Steady, T=15..320)
##   4. Co-Translational Ribosome Slowdown Rescue Sweep (0.5x .. 2.0x)

func _run(
	ql: QuantumLattice, ribo: float, prot: float, chap: float,
	mean_atp: float, osc_on: bool, osc_amp: float, period: int,
	ticks: int, init_fibril: float = 0.0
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
		wc.step(ql, 0.05, 1, false, chap > 0.25)
	return wc

func _init() -> void:
	print("=== Running Whole-Cell CA Phase-Diagram & Wet-Lab Prediction Sweeps ===")
	var ql := QuantumLattice.new(QuantumLattice.TOTAL_QNEURONS, 133742)

	# 1. 6x6 Chaperone x Proteasome Phase Grid (ribo=1.25, steady ATP=3.2 mM)
	var rates := [0.25, 0.50, 0.75, 1.00, 1.25, 1.50]
	var grid := []
	for c in rates:
		for p in rates:
			var wc := _run(ql, 1.25, float(p), float(c), 3.2, false, 0.0, 240, 800)
			grid.append({
				"chap": float(c),
				"prot": float(p),
				"lambda": snapped(wc.load_lambda, 0.001),
				"misfold_um": snapped(wc.misfolded_pool_um, 0.001),
				"clog": snapped(wc.proteasome_clog_frac, 0.001),
				"fibril_um": snapped(wc.fibril_mass_um, 0.001),
				"collapsed": wc.amyloid_collapsed
			})

	# 2. Bistable Hysteresis Sweep (ribo=1.25, chap=0.85, steady ATP=3.2 mM)
	var p_vals := [1.50, 1.25, 1.00, 0.85, 0.70, 0.55, 0.40, 0.25]
	var hyst_down := []
	var hyst_up := []
	var wc_down := WholeCellCA.new()
	wc_down.ribosome_rate = 1.25; wc_down.chaperone_rate = 0.85; wc_down.mito_mean_atp_target = 3.2
	wc_down.reset_state(0.0)
	for pv in p_vals:
		wc_down.proteasome_rate = float(pv)
		for _t in range(600):
			wc_down.step(ql, 0.05, 1, false, true)
		hyst_down.append({
			"prot": float(pv),
			"fibril_um": snapped(wc_down.fibril_mass_um, 0.001),
			"clog": snapped(wc_down.proteasome_clog_frac, 0.001),
			"collapsed": wc_down.amyloid_collapsed
		})

	var p_vals_up := [0.25, 0.40, 0.55, 0.70, 0.85, 1.00, 1.25, 1.50, 1.80]
	var wc_up := WholeCellCA.new()
	wc_up.ribosome_rate = 1.25; wc_up.chaperone_rate = 0.85; wc_up.mito_mean_atp_target = 3.2
	wc_up.reset_state(0.0)
	wc_up.proteasome_rate = 0.25
	for _t in range(600):
		wc_up.step(ql, 0.05, 1, false, true)
	for pv in p_vals_up:
		wc_up.proteasome_rate = float(pv)
		for _t in range(600):
			wc_up.step(ql, 0.05, 1, false, true)
		hyst_up.append({
			"prot": float(pv),
			"fibril_um": snapped(wc_up.fibril_mass_um, 0.001),
			"clog": snapped(wc_up.proteasome_clog_frac, 0.001),
			"collapsed": wc_up.amyloid_collapsed
		})

	# 3. Matched-Mean-ATP (~2.2 mM) Oscillation Period Sweep (ribo=1.25, prot=0.65, chap=0.75)
	var osc_periods := [0, 15, 30, 60, 120, 180, 240, 320]
	var osc_sweep := []
	for per in osc_periods:
		var is_osc: bool = int(per) > 0
		var wc := _run(ql, 1.25, 0.65, 0.75, 2.2, is_osc, 1.45, int(per) if is_osc else 240, 960)
		osc_sweep.append({
			"period_ticks": int(per),
			"mean_atp": snapped(wc.get_mean_atp(), 0.001),
			"min_atp": snapped(wc.atp_min, 0.001),
			"max_atp": snapped(wc.atp_max, 0.001),
			"misfold_um": snapped(wc.misfolded_pool_um, 0.001),
			"fibril_um": snapped(wc.fibril_mass_um, 0.001),
			"clog": snapped(wc.proteasome_clog_frac, 0.001),
			"collapsed": wc.amyloid_collapsed
		})

	# 4. Ribosome Extrusion Slowdown Rescue Sweep under impaired clearance (prot=0.45, chap=0.75, steady 3.2 mM)
	var ribo_vals := [0.50, 0.65, 0.80, 1.00, 1.30, 1.60, 2.00]
	var ribo_sweep := []
	for rv in ribo_vals:
		var wc := _run(ql, float(rv), 0.45, 0.75, 3.2, false, 0.0, 240, 800)
		ribo_sweep.append({
			"ribo_rate": float(rv),
			"lambda": snapped(wc.load_lambda, 0.001),
			"misfold_um": snapped(wc.misfolded_pool_um, 0.001),
			"fibril_um": snapped(wc.fibril_mass_um, 0.001),
			"collapsed": wc.amyloid_collapsed
		})

	var out := {
		"grid_6x6": grid,
		"hysteresis_down": hyst_down,
		"hysteresis_up": hyst_up,
		"osc_period_sweep": osc_sweep,
		"ribo_rescue_sweep": ribo_sweep
	}
	var f := FileAccess.open("res://data/whole_cell_phase_data.json", FileAccess.WRITE)
	f.store_string(JSON.stringify(out, "  "))
	f.close()

	print("\n--- Matched Mean-ATP (~2.2 mM) Oscillation Period Sweep ---")
	for row in osc_sweep:
		print("  T=%3d | meanATP=%.2f (%.2f..%.2f) | misfold=%.2f | fibril=%.2f | collapsed=%s" % [
			row["period_ticks"], row["mean_atp"], row["min_atp"], row["max_atp"],
			row["misfold_um"], row["fibril_um"], str(row["collapsed"])
		])
	print("\n--- Bistable Hysteresis (chap=0.85, ribo=1.25) ---")
	print("  Down: ", hyst_down)
	print("  Up  : ", hyst_up)
	print("\n--- Ribosome Slowdown Rescue (prot=0.45, chap=0.75) ---")
	for row in ribo_sweep:
		print("  Ribo=%.2fx | lambda=%.3f | misfold=%.2f | fibril=%.2f | collapsed=%s" % [
			row["ribo_rate"], row["lambda"], row["misfold_um"], row["fibril_um"], str(row["collapsed"])
		])
	print("\nSaved res://data/whole_cell_phase_data.json")
	quit(0)
