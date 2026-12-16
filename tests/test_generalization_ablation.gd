extends SceneTree

func _init() -> void:
	print("=== FiberFold Zero-Shot Generalization & CA Fitness Ablation ===")
	var sim := ProteinSim.new()
	var tiers := [
		{"name": "Low (20 ep)", "epochs": 20, "steps": 260},
		{"name": "Mid (80 ep)", "epochs": 80, "steps": 260},
		{"name": "Converged (450 ep)", "epochs": 450, "steps": 260},
	]
	var proteins := ["1YRF", "1L2Y", "2F21", "2BEG"]

	for tier in tiers:
		sim.retrain_brain(int(tier["epochs"]))
		print("\n--- Tier: %s | R2=%.4f | Cos=%.4f (Teacher OFF) ---" % [
			tier["name"], sim.brain_r2, sim.brain_cos
		])
		for pid in proteins:
			sim.select_protein(pid)
			sim.thermal_stress = 1
			sim.prion_seed = false
			sim.chaperone_enabled = false
			for _i in range(int(tier["steps"])):
				sim.step(2)
			print("  %-4s | Rg=%6.3f A (PDB %6.3f A) | RMSD=%6.3f A | Q=%.3f" % [
				pid, sim.hero_rg, sim.target_rg, sim.hero_rmsd, sim.hero_q
			])

	print("\n=== Ablation Complete ===")
	quit(0)
