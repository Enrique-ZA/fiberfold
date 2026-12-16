extends Node3D

## FiberFold Studio 3D Visualization
## Renders:
##   1. Hero Protein (C_alpha spheres + connected backbone bonds + hydrophobic sidechains)
##   2. Native H-Bond / Contact Bridges & Non-native Trap Cross-links (MultiMesh)
##   3. Ghost PDB Experimental Overlay (toggle with G)
##   4. 7 Ensemble Proteins with connected backbone bonds + Chaperone capture trajectory
##   5. 7-Fold Symmetric GroEL/GroES Chaperonin Barrel (hydrophobic amber -> ATP gold -> hydrophilic emerald)
##   6. 50,000-QNeuron Hydration Shell Halo (MultiMesh driven by QuantumLattice ampX/ampY)
##   7. Dual-Card Scientific HUD + Pill Control Bar

const HYDRATION_VIS_COUNT := 2000

var sim: ProteinSim
var paused: bool = false
var show_hydration: bool = true
var show_pdb_ghost: bool = true

# Camera orbit (framed slightly right so Hero at (0,0,0), Ensemble at left-arc, GroEL at +18.5 fit cleanly)
var cam: Camera3D
var cam_yaw: float = 0.28
var cam_pitch: float = 0.24
var cam_dist: float = 47.0
var cam_target: Vector3 = Vector3(1.8, 0.0, 0.0)
var dragging: bool = false

# Hero 3D nodes
var hero_root: Node3D
var hero_beads: Array[MeshInstance3D] = []
var hero_bonds: Array[MeshInstance3D] = []
var hero_sidechains: Array[MeshInstance3D] = []
var hero_sidechain_idx: Array[int] = []
var ghost_root: Node3D
var ghost_beads: Array[MeshInstance3D] = []
var ghost_bonds: Array[MeshInstance3D] = []
var bridges_multimesh: MultiMeshInstance3D

# Ensemble & Hydration
var ensemble_beads_mm: MultiMeshInstance3D
var ensemble_bonds_mm: MultiMeshInstance3D
var hydration_mm: MultiMeshInstance3D

# Sculpted 7-Fold GroEL/GroES Barrel & Whole-Cell CA Organelles
var chaperone_root: Node3D
var groes_lid: Node3D
var groel_cis_mat: StandardMaterial3D
var groel_trans_mat: StandardMaterial3D
var groel_atp_ring_mat: StandardMaterial3D
var groes_lid_mat: StandardMaterial3D

var ribosome_root: Node3D
var ribo_mat: StandardMaterial3D
var proteasome_root: Node3D
var prot_barrel_mat: StandardMaterial3D
var prot_cap_mat: StandardMaterial3D
var mito_root: Node3D
var mito_ring_mat: StandardMaterial3D

# HUD
var hud_left_label: Label
var hud_right_label: Label
var btn_whole_cell: Button
var btn_mito_osc: Button
var btn_ribo: Button
var btn_prot: Button
var btn_denovo: Button
var btn_ghost: Button
var btn_chap: Button
var btn_heat: Button
var btn_prion: Button
var btn_hyd: Button

func _ready() -> void:
	sim = ProteinSim.new()
	_setup_environment()
	_setup_stage_pedestal()
	_setup_camera()
	_setup_chaperone_barrel()
	_setup_whole_cell_organelles()
	_setup_hydration_field()
	_setup_ensemble_multimeshes()
	_setup_bridges_multimesh()
	_rebuild_hero_meshes()
	_setup_hud()

func _setup_environment() -> void:
	var env := Environment.new()
	env.background_mode = Environment.BG_COLOR
	env.background_color = Color(0.024, 0.034, 0.058, 1.0)
	env.tonemap_mode = Environment.TONE_MAPPER_ACES
	env.glow_enabled = true
	env.glow_intensity = 0.45
	env.glow_bloom = 0.18
	env.ambient_light_source = Environment.AMBIENT_SOURCE_COLOR
	env.ambient_light_color = Color(0.16, 0.22, 0.34, 1.0)
	env.ambient_light_energy = 0.72

	var we := WorldEnvironment.new()
	we.environment = env
	add_child(we)

	var key_light := DirectionalLight3D.new()
	key_light.rotation_degrees = Vector3(-42, 32, 0)
	key_light.light_energy = 1.75
	key_light.light_color = Color(1.0, 0.97, 0.92)
	add_child(key_light)

	var rim_light := DirectionalLight3D.new()
	rim_light.rotation_degrees = Vector3(22, -138, 0)
	rim_light.light_energy = 0.95
	rim_light.light_color = Color(0.32, 0.74, 1.0)
	add_child(rim_light)

	var fill_light := OmniLight3D.new()
	fill_light.position = Vector3(8.0, -10.0, 16.0)
	fill_light.omni_range = 75.0
	fill_light.light_energy = 0.7
	fill_light.light_color = Color(0.22, 0.85, 0.72)
	add_child(fill_light)

func _setup_stage_pedestal() -> void:
	# Subtle calibrated Angstrom reference rings on floor (y = -14)
	var floor_mat := StandardMaterial3D.new()
	floor_mat.albedo_color = Color(0.14, 0.28, 0.44, 0.22)
	floor_mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA
	floor_mat.shading_mode = BaseMaterial3D.SHADING_MODE_UNSHADED

	for rad in [10.0, 20.0, 30.0]:
		var ring := MeshInstance3D.new()
		var t := TorusMesh.new()
		t.inner_radius = rad - 0.06
		t.outer_radius = rad + 0.06
		t.rings = 48
		t.ring_segments = 6
		ring.mesh = t
		ring.material_override = floor_mat
		ring.position = Vector3(2.0, -13.5, 0.0)
		add_child(ring)

func _setup_camera() -> void:
	cam = Camera3D.new()
	cam.fov = 44.0
	cam.near = 0.1
	cam.far = 300.0
	add_child(cam)
	_update_camera()

func _update_camera() -> void:
	var offset := Vector3(
		cos(cam_pitch) * sin(cam_yaw),
		sin(cam_pitch),
		cos(cam_pitch) * cos(cam_yaw)
	) * cam_dist
	cam.position = cam_target + offset
	cam.look_at(cam_target, Vector3.UP)

func _setup_chaperone_barrel() -> void:
	chaperone_root = Node3D.new()
	chaperone_root.position = Vector3(18.5, 0.0, 0.0)
	add_child(chaperone_root)

	groel_cis_mat = StandardMaterial3D.new()
	groel_cis_mat.albedo_color = Color(0.14, 0.68, 0.62, 0.48)
	groel_cis_mat.emission_enabled = true
	groel_cis_mat.emission = Color(0.10, 0.55, 0.48)
	groel_cis_mat.emission_energy_multiplier = 0.35
	groel_cis_mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA
	groel_cis_mat.roughness = 0.24
	groel_cis_mat.metallic = 0.35

	groel_trans_mat = StandardMaterial3D.new()
	groel_trans_mat.albedo_color = Color(0.16, 0.36, 0.52, 0.34)
	groel_trans_mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA
	groel_trans_mat.roughness = 0.35
	groel_trans_mat.metallic = 0.28

	groel_atp_ring_mat = StandardMaterial3D.new()
	groel_atp_ring_mat.albedo_color = Color(0.98, 0.78, 0.22, 0.85)
	groel_atp_ring_mat.emission_enabled = true
	groel_atp_ring_mat.emission = Color(1.0, 0.75, 0.18)
	groel_atp_ring_mat.emission_energy_multiplier = 0.4
	groel_atp_ring_mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA

	groes_lid_mat = StandardMaterial3D.new()
	groes_lid_mat.albedo_color = Color(0.22, 0.82, 0.74, 0.45)
	groes_lid_mat.emission_enabled = true
	groes_lid_mat.emission = Color(0.18, 0.72, 0.65)
	groes_lid_mat.emission_energy_multiplier = 0.3
	groes_lid_mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA
	groes_lid_mat.roughness = 0.22

	# 7-Fold GroEL cis & trans subunit lobes
	var lobe_mesh := CapsuleMesh.new()
	lobe_mesh.radius = 1.15
	lobe_mesh.height = 4.4
	lobe_mesh.radial_segments = 14
	lobe_mesh.rings = 6

	for ring_idx in [-1, 1]:
		var mat := groel_cis_mat if ring_idx == 1 else groel_trans_mat
		var y_off := 2.35 if ring_idx == 1 else -2.35
		for s in range(7):
			var ang := float(s) * TAU / 7.0
			var subunit := MeshInstance3D.new()
			subunit.mesh = lobe_mesh
			subunit.material_override = mat
			subunit.position = Vector3(cos(ang) * 4.8, y_off, sin(ang) * 4.8)
			subunit.rotation = Vector3(0.0, -ang, 0.14 * float(ring_idx))
			chaperone_root.add_child(subunit)

	# Equatorial ATP Allosteric Ring
	var eq_ring := MeshInstance3D.new()
	var eq_torus := TorusMesh.new()
	eq_torus.inner_radius = 4.35
	eq_torus.outer_radius = 5.15
	eq_torus.rings = 32
	eq_torus.ring_segments = 14
	eq_ring.mesh = eq_torus
	eq_ring.material_override = groel_atp_ring_mat
	chaperone_root.add_child(eq_ring)

	# 7-Fold GroES Dome Lid
	groes_lid = Node3D.new()
	groes_lid.position = Vector3(0, 7.6, 0)
	chaperone_root.add_child(groes_lid)

	var dome_mesh := SphereMesh.new()
	dome_mesh.radius = 4.9
	dome_mesh.height = 2.6
	var dome := MeshInstance3D.new()
	dome.mesh = dome_mesh
	dome.material_override = groes_lid_mat
	groes_lid.add_child(dome)

	var lid_ring := MeshInstance3D.new()
	var lid_torus := TorusMesh.new()
	lid_torus.inner_radius = 4.2
	lid_torus.outer_radius = 5.0
	lid_torus.rings = 28
	lid_torus.ring_segments = 12
	lid_ring.mesh = lid_torus
	lid_ring.material_override = groes_lid_mat
	lid_ring.position = Vector3(0, -0.7, 0)
	groes_lid.add_child(lid_ring)

func _setup_whole_cell_organelles() -> void:
	# 1. 80S Ribosome Exit Tunnel (upper left)
	ribosome_root = Node3D.new()
	ribosome_root.position = Vector3(-17.8, 4.4, 0.0)
	add_child(ribosome_root)

	ribo_mat = StandardMaterial3D.new()
	ribo_mat.albedo_color = Color(0.24, 0.54, 0.96, 0.72)
	ribo_mat.emission_enabled = true
	ribo_mat.emission = Color(0.18, 0.48, 0.95)
	ribo_mat.emission_energy_multiplier = 0.45
	ribo_mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA
	ribo_mat.roughness = 0.28

	var lsu := MeshInstance3D.new()
	var lsu_mesh := SphereMesh.new(); lsu_mesh.radius = 2.6; lsu_mesh.height = 4.0
	lsu.mesh = lsu_mesh; lsu.material_override = ribo_mat
	ribosome_root.add_child(lsu)

	var ssu := MeshInstance3D.new()
	var ssu_mesh := SphereMesh.new(); ssu_mesh.radius = 1.9; ssu_mesh.height = 2.8
	ssu.mesh = ssu_mesh; ssu.material_override = ribo_mat
	ssu.position = Vector3(0.0, 2.2, 0.0)
	ribosome_root.add_child(ssu)

	var exit_ring := MeshInstance3D.new()
	var er_torus := TorusMesh.new(); er_torus.inner_radius = 0.85; er_torus.outer_radius = 1.35
	exit_ring.mesh = er_torus; exit_ring.material_override = groel_atp_ring_mat
	exit_ring.position = Vector3(2.2, -0.3, 0.0)
	exit_ring.rotation = Vector3(0.0, 0.0, PI * 0.5)
	ribosome_root.add_child(exit_ring)

	# 2. 26S Proteasome Barrel (lower left)
	proteasome_root = Node3D.new()
	proteasome_root.position = Vector3(-17.8, -5.8, 0.0)
	add_child(proteasome_root)

	prot_barrel_mat = StandardMaterial3D.new()
	prot_barrel_mat.albedo_color = Color(0.56, 0.28, 0.92, 0.65)
	prot_barrel_mat.emission_enabled = true
	prot_barrel_mat.emission = Color(0.48, 0.22, 0.86)
	prot_barrel_mat.emission_energy_multiplier = 0.45
	prot_barrel_mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA
	prot_barrel_mat.roughness = 0.25

	prot_cap_mat = StandardMaterial3D.new()
	prot_cap_mat.albedo_color = Color(0.86, 0.42, 0.98, 0.72)
	prot_cap_mat.emission_enabled = true
	prot_cap_mat.emission = Color(0.82, 0.34, 0.95)
	prot_cap_mat.emission_energy_multiplier = 0.5
	prot_cap_mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA

	for r_i in range(4):
		var ring := MeshInstance3D.new()
		var rm := TorusMesh.new(); rm.inner_radius = 1.3; rm.outer_radius = 2.05
		ring.mesh = rm; ring.material_override = prot_barrel_mat
		ring.position = Vector3(0.0, (float(r_i) - 1.5) * 1.15, 0.0)
		proteasome_root.add_child(ring)
	for cap_y in [-2.6, 2.6]:
		var cap := MeshInstance3D.new()
		var cm := CylinderMesh.new(); cm.top_radius = 1.9; cm.bottom_radius = 1.9; cm.height = 1.0
		cap.mesh = cm; cap.material_override = prot_cap_mat
		cap.position = Vector3(0.0, cap_y, 0.0)
		proteasome_root.add_child(cap)

	# 3. Mitochondrial Bioenergetic Cristae Ring (base)
	mito_root = Node3D.new()
	mito_root.position = Vector3(0.0, -11.4, 0.0)
	add_child(mito_root)

	mito_ring_mat = StandardMaterial3D.new()
	mito_ring_mat.albedo_color = Color(0.16, 0.90, 0.56, 0.72)
	mito_ring_mat.emission_enabled = true
	mito_ring_mat.emission = Color(0.14, 0.88, 0.52)
	mito_ring_mat.emission_energy_multiplier = 0.85
	mito_ring_mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA
	mito_ring_mat.roughness = 0.22

	var mito_outer := MeshInstance3D.new()
	var mo_torus := TorusMesh.new(); mo_torus.inner_radius = 6.2; mo_torus.outer_radius = 7.0; mo_torus.rings = 48
	mito_outer.mesh = mo_torus; mito_outer.material_override = mito_ring_mat
	mito_root.add_child(mito_outer)

	var mito_inner := MeshInstance3D.new()
	var mi_torus := TorusMesh.new(); mi_torus.inner_radius = 4.4; mi_torus.outer_radius = 5.0; mi_torus.rings = 40
	mito_inner.mesh = mi_torus; mito_inner.material_override = mito_ring_mat
	mito_root.add_child(mito_inner)

	for k in range(10):
		var a := float(k) * TAU / 10.0
		var cr := MeshInstance3D.new()
		var cm := BoxMesh.new(); cm.size = Vector3(1.5, 0.45, 0.45)
		cr.mesh = cm; cr.material_override = mito_ring_mat
		cr.position = Vector3(cos(a) * 5.5, 0.0, sin(a) * 5.5)
		cr.rotation = Vector3(0.0, -a, 0.0)
		mito_root.add_child(cr)

func _setup_hydration_field() -> void:
	hydration_mm = MultiMeshInstance3D.new()
	var mm := MultiMesh.new()
	mm.transform_format = MultiMesh.TRANSFORM_3D
	mm.use_colors = true
	mm.instance_count = HYDRATION_VIS_COUNT

	var sph := SphereMesh.new()
	sph.radius = 0.11
	sph.height = 0.22
	sph.radial_segments = 6
	sph.rings = 4
	mm.mesh = sph

	var mat := StandardMaterial3D.new()
	mat.vertex_color_use_as_albedo = true
	mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA
	mat.albedo_color = Color(1, 1, 1, 0.24)
	mat.shading_mode = BaseMaterial3D.SHADING_MODE_UNSHADED
	hydration_mm.material_override = mat
	hydration_mm.multimesh = mm
	add_child(hydration_mm)

func _setup_ensemble_multimeshes() -> void:
	var max_chains := ProteinSim.ENSEMBLE_COUNT - 1
	var max_res := 35

	ensemble_beads_mm = MultiMeshInstance3D.new()
	var bmm := MultiMesh.new()
	bmm.transform_format = MultiMesh.TRANSFORM_3D
	bmm.use_colors = true
	bmm.instance_count = max_chains * max_res
	var sph := SphereMesh.new()
	sph.radius = 0.34
	sph.height = 0.68
	sph.radial_segments = 10
	sph.rings = 6
	bmm.mesh = sph
	var bmat := StandardMaterial3D.new()
	bmat.vertex_color_use_as_albedo = true
	bmat.roughness = 0.26
	bmat.metallic = 0.18
	ensemble_beads_mm.material_override = bmat
	ensemble_beads_mm.multimesh = bmm
	add_child(ensemble_beads_mm)

	ensemble_bonds_mm = MultiMeshInstance3D.new()
	var cmm := MultiMesh.new()
	cmm.transform_format = MultiMesh.TRANSFORM_3D
	cmm.use_colors = true
	cmm.instance_count = max_chains * (max_res - 1)
	var cyl := CylinderMesh.new()
	cyl.top_radius = 0.13
	cyl.bottom_radius = 0.13
	cyl.height = 1.0
	cyl.radial_segments = 8
	cmm.mesh = cyl
	var cmat := StandardMaterial3D.new()
	cmat.vertex_color_use_as_albedo = true
	cmat.roughness = 0.35
	ensemble_bonds_mm.material_override = cmat
	ensemble_bonds_mm.multimesh = cmm
	add_child(ensemble_bonds_mm)

func _setup_bridges_multimesh() -> void:
	bridges_multimesh = MultiMeshInstance3D.new()
	var mm := MultiMesh.new()
	mm.transform_format = MultiMesh.TRANSFORM_3D
	mm.use_colors = true
	mm.instance_count = 256
	var cyl := CylinderMesh.new()
	cyl.top_radius = 0.055
	cyl.bottom_radius = 0.055
	cyl.height = 1.0
	cyl.radial_segments = 6
	mm.mesh = cyl
	var mat := StandardMaterial3D.new()
	mat.vertex_color_use_as_albedo = true
	mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA
	mat.shading_mode = BaseMaterial3D.SHADING_MODE_UNSHADED
	bridges_multimesh.material_override = mat
	bridges_multimesh.multimesh = mm
	add_child(bridges_multimesh)

func _is_helix(idx: int) -> bool:
	for h in sim.helices:
		if idx >= int(h[0]) and idx <= int(h[1]):
			return true
	return false

func _is_sheet(idx: int) -> bool:
	for s in sim.sheets:
		if idx >= int(s[0]) and idx <= int(s[1]):
			return true
	return false

func _rebuild_hero_meshes() -> void:
	if hero_root != null:
		hero_root.queue_free()
	if ghost_root != null:
		ghost_root.queue_free()

	hero_root = Node3D.new()
	add_child(hero_root)
	ghost_root = Node3D.new()
	add_child(ghost_root)

	hero_beads.clear()
	hero_bonds.clear()
	hero_sidechains.clear()
	hero_sidechain_idx.clear()
	ghost_beads.clear()
	ghost_bonds.clear()

	var bead_mesh := SphereMesh.new()
	bead_mesh.radius = 0.56
	bead_mesh.height = 1.12
	bead_mesh.radial_segments = 20
	bead_mesh.rings = 12

	var bond_mesh := CylinderMesh.new()
	bond_mesh.top_radius = 0.21
	bond_mesh.bottom_radius = 0.21
	bond_mesh.height = 1.0
	bond_mesh.radial_segments = 12

	var sc_mesh := SphereMesh.new()
	sc_mesh.radius = 0.34
	sc_mesh.height = 0.68
	sc_mesh.radial_segments = 12
	sc_mesh.rings = 8

	var ghost_bead_mat := StandardMaterial3D.new()
	ghost_bead_mat.albedo_color = Color(0.85, 0.92, 1.0, 0.22)
	ghost_bead_mat.transparency = BaseMaterial3D.TRANSPARENCY_ALPHA
	ghost_bead_mat.shading_mode = BaseMaterial3D.SHADING_MODE_UNSHADED

	var ghost_bond_mesh := CylinderMesh.new()
	ghost_bond_mesh.top_radius = 0.11
	ghost_bond_mesh.bottom_radius = 0.11
	ghost_bond_mesh.height = 1.0
	ghost_bond_mesh.radial_segments = 8

	for i in range(sim.n_res):
		var b := MeshInstance3D.new()
		b.mesh = bead_mesh
		var m := StandardMaterial3D.new()
		m.roughness = 0.20
		m.metallic = 0.24
		m.emission_enabled = true
		m.emission_energy_multiplier = 0.22
		b.material_override = m
		hero_root.add_child(b)
		hero_beads.append(b)

		if i < sim.core_residues.size() and sim.core_residues[i]:
			var sc := MeshInstance3D.new()
			sc.mesh = sc_mesh
			var scm := StandardMaterial3D.new()
			scm.albedo_color = Color(1.0, 0.72, 0.18)
			scm.emission_enabled = true
			scm.emission = Color(0.95, 0.58, 0.10)
			scm.emission_energy_multiplier = 0.35
			scm.roughness = 0.25
			sc.material_override = scm
			hero_root.add_child(sc)
			hero_sidechains.append(sc)
			hero_sidechain_idx.append(i)

		var gb := MeshInstance3D.new()
		gb.mesh = bead_mesh
		gb.scale = Vector3(0.65, 0.65, 0.65)
		gb.material_override = ghost_bead_mat
		ghost_root.add_child(gb)
		ghost_beads.append(gb)

	for i in range(sim.n_res - 1):
		var c := MeshInstance3D.new()
		c.mesh = bond_mesh
		var m := StandardMaterial3D.new()
		m.albedo_color = Color(0.74, 0.86, 0.98)
		m.roughness = 0.28
		m.metallic = 0.22
		c.material_override = m
		hero_root.add_child(c)
		hero_bonds.append(c)

		var gc := MeshInstance3D.new()
		gc.mesh = ghost_bond_mesh
		gc.material_override = ghost_bead_mat
		ghost_root.add_child(gc)
		ghost_bonds.append(gc)

func _setup_hud() -> void:
	var canvas := CanvasLayer.new()
	add_child(canvas)

	var make_card := func(pos: Vector2, min_w: float) -> Label:
		var panel := PanelContainer.new()
		panel.position = pos
		panel.custom_minimum_size = Vector2(min_w, 0)
		var style := StyleBoxFlat.new()
		style.bg_color = Color(0.04, 0.06, 0.11, 0.84)
		style.border_color = Color(0.20, 0.56, 0.82, 0.55)
		style.set_border_width_all(1)
		style.set_corner_radius_all(8)
		style.set_content_margin_all(12)
		panel.add_theme_stylebox_override("panel", style)
		canvas.add_child(panel)
		var lbl := Label.new()
		lbl.add_theme_font_size_override("font_size", 14)
		lbl.add_theme_color_override("font_color", Color(0.88, 0.94, 1.0))
		panel.add_child(lbl)
		return lbl

	hud_left_label = make_card.call(Vector2(18, 18), 470.0)
	hud_right_label = make_card.call(Vector2(980, 18), 602.0)

	var hbox_wc := HBoxContainer.new()
	hbox_wc.position = Vector2(18, 804)
	hbox_wc.add_theme_constant_override("separation", 6)
	canvas.add_child(hbox_wc)

	var add_wc_btn := func(txt: String, cb: Callable) -> Button:
		var btn := Button.new()
		btn.text = txt
		btn.add_theme_font_size_override("font_size", 13)
		btn.pressed.connect(cb)
		hbox_wc.add_child(btn)
		return btn

	btn_whole_cell = add_wc_btn.call("W: Whole-Cell OFF", func(): sim.toggle_whole_cell())
	btn_mito_osc = add_wc_btn.call("M: Mito Osc OFF", func(): sim.toggle_mito_osc())
	btn_ribo = add_wc_btn.call("E: Ribo 1.0x", func(): sim.cycle_ribosome_rate())
	btn_prot = add_wc_btn.call("U: Prot 1.0x", func(): sim.cycle_proteasome_rate())

	var hbox := HBoxContainer.new()
	hbox.position = Vector2(18, 848)
	hbox.add_theme_constant_override("separation", 6)
	canvas.add_child(hbox)

	var add_btn := func(txt: String, cb: Callable) -> Button:
		var btn := Button.new()
		btn.text = txt
		btn.add_theme_font_size_override("font_size", 13)
		btn.pressed.connect(cb)
		hbox.add_child(btn)
		return btn

	add_btn.call("1: HP35", func(): sim.select_protein("1YRF"); _rebuild_hero_meshes())
	add_btn.call("2: Trp-cage", func(): sim.select_protein("1L2Y"); _rebuild_hero_meshes())
	add_btn.call("3: WW Sheet", func(): sim.select_protein("2F21"); _rebuild_hero_meshes())
	add_btn.call("4: Amyloid", func(): sim.select_protein("2BEG"); _rebuild_hero_meshes())
	btn_denovo = add_btn.call("D: De Novo OFF", func(): sim.toggle_de_novo())
	btn_ghost = add_btn.call("G: Ghost ON", func(): show_pdb_ghost = not show_pdb_ghost)
	btn_chap = add_btn.call("C: Chaperone ON", func(): sim.chaperone_enabled = not sim.chaperone_enabled)
	btn_heat = add_btn.call("H: Stress (1)", func(): sim.thermal_stress = 1 if sim.thermal_stress >= 5 else sim.thermal_stress + 2)
	btn_prion = add_btn.call("P: Prion OFF", func(): sim.prion_seed = not sim.prion_seed)
	btn_hyd = add_btn.call("F: Hydration ON", func(): show_hydration = not show_hydration; hydration_mm.visible = show_hydration)
	add_btn.call("R: Reset", func(): sim.reset_chains())

func _unhandled_input(event: InputEvent) -> void:
	if event is InputEventMouseButton:
		var mb := event as InputEventMouseButton
		if mb.button_index == MOUSE_BUTTON_LEFT:
			dragging = mb.pressed
		elif mb.button_index == MOUSE_BUTTON_WHEEL_UP:
			cam_dist = clampf(cam_dist - 2.5, 14.0, 95.0)
			_update_camera()
		elif mb.button_index == MOUSE_BUTTON_WHEEL_DOWN:
			cam_dist = clampf(cam_dist + 2.5, 14.0, 95.0)
			_update_camera()
	elif event is InputEventMouseMotion and dragging:
		var mm := event as InputEventMouseMotion
		cam_yaw -= mm.relative.x * 0.008
		cam_pitch = clampf(cam_pitch + mm.relative.y * 0.008, -1.2, 1.2)
		_update_camera()
	elif event is InputEventKey and event.pressed:
		match event.keycode:
			KEY_1: sim.select_protein("1YRF"); _rebuild_hero_meshes()
			KEY_2: sim.select_protein("1L2Y"); _rebuild_hero_meshes()
			KEY_3: sim.select_protein("2F21"); _rebuild_hero_meshes()
			KEY_4: sim.select_protein("2BEG"); _rebuild_hero_meshes()
			KEY_W: sim.toggle_whole_cell()
			KEY_M: sim.toggle_mito_osc()
			KEY_E: sim.cycle_ribosome_rate()
			KEY_U: sim.cycle_proteasome_rate()
			KEY_D: sim.toggle_de_novo()
			KEY_G: show_pdb_ghost = not show_pdb_ghost
			KEY_C: sim.chaperone_enabled = not sim.chaperone_enabled
			KEY_H: sim.thermal_stress = 1 if sim.thermal_stress >= 5 else sim.thermal_stress + 2
			KEY_P: sim.prion_seed = not sim.prion_seed
			KEY_F: show_hydration = not show_hydration; hydration_mm.visible = show_hydration
			KEY_R: sim.reset_chains()
			KEY_SPACE: paused = not paused

func _process(_delta: float) -> void:
	if not paused:
		sim.step(2)

	_render_hero()
	_render_pdb_ghost()
	_render_bridges()
	_render_ensemble()
	_render_chaperone()
	_render_whole_cell_organelles()
	if show_hydration:
		_render_hydration()
	_update_hud()

static func _bond_transform(p0: Vector3, p1: Vector3) -> Transform3D:
	var mid := (p0 + p1) * 0.5
	var dir := p1 - p0
	var length := dir.length()
	if length < 0.001:
		return Transform3D(Basis.IDENTITY.scaled_local(Vector3(1.0, 0.01, 1.0)), mid)
	var b := Basis(Quaternion(Vector3.UP, dir / length)).scaled_local(Vector3(1.0, length, 1.0))
	return Transform3D(b, mid)

func _render_hero() -> void:
	var trapped := sim.chain_trapped[0]
	for i in range(sim.n_res):
		var pos := sim.get_chain_pos(0, i)
		hero_beads[i].position = pos
		var mat := hero_beads[i].material_override as StandardMaterial3D
		var col: Color
		if trapped:
			col = Color(0.95, 0.22, 0.45)
		elif i < sim.core_residues.size() and sim.core_residues[i]:
			col = Color(0.98, 0.72, 0.16)
		elif _is_sheet(i):
			col = Color(0.95, 0.26, 0.58) if sim.is_amyloid else Color(0.68, 0.36, 0.98)
		elif _is_helix(i):
			col = Color(0.16, 0.84, 0.96)
		else:
			col = Color(0.58, 0.78, 0.96)
		mat.albedo_color = col
		mat.emission = col

	for i in range(sim.n_res - 1):
		hero_bonds[i].transform = _bond_transform(hero_beads[i].position, hero_beads[i + 1].position)

	# Hydrophobic core sidechains protruding radially
	for s_idx in range(hero_sidechains.size()):
		var ri := hero_sidechain_idx[s_idx]
		var p := hero_beads[ri].position
		var radial := p.normalized() if p.length_squared() > 0.01 else Vector3.UP
		hero_sidechains[s_idx].position = p + radial * 0.82

func _render_pdb_ghost() -> void:
	ghost_root.visible = show_pdb_ghost
	if not show_pdb_ghost:
		return
	var inv_rot := sim.hero_align_basis.inverse()
	for i in range(sim.n_res):
		ghost_beads[i].position = inv_rot * sim.target_coords[i]
	for i in range(sim.n_res - 1):
		ghost_bonds[i].transform = _bond_transform(ghost_beads[i].position, ghost_beads[i + 1].position)

func _render_bridges() -> void:
	var mm := bridges_multimesh.multimesh
	var idx := 0
	# Formed contacts (electric cyan in PDB-prior mode; violet-gold in pure-sequence De Novo mode)
	var use_dn := sim.de_novo_mode and sim.contact_brain_loaded
	var b_ci := sim.dn_contacts_i if use_dn else sim.contacts_i
	var b_cj := sim.dn_contacts_j if use_dn else sim.contacts_j
	var b_cd := sim.dn_contacts_d if use_dn else sim.contacts_d
	var bridge_col := Color(0.92, 0.56, 1.0, 0.52) if use_dn else Color(0.22, 0.92, 1.0, 0.42)
	for c in range(b_ci.size()):
		if idx >= mm.instance_count:
			break
		var ci := b_ci[c]; var cj := b_cj[c]
		if b_cd[c] > 9500:
			continue
		var p0 := hero_beads[ci].position; var p1 := hero_beads[cj].position
		var d := p0.distance_to(p1)
		if d <= float(b_cd[c]) / float(ProteinSim.SCALE) * 1.25:
			mm.set_instance_transform(idx, _bond_transform(p0, p1))
			mm.set_instance_color(idx, bridge_col)
			idx += 1
	# Non-native kinetic trap cross-links (crimson)
	for pair in sim.chain_trap_pairs[0]:
		if idx >= mm.instance_count:
			break
		var p0 := hero_beads[int(pair[0])].position; var p1 := hero_beads[int(pair[1])].position
		mm.set_instance_transform(idx, _bond_transform(p0, p1))
		mm.set_instance_color(idx, Color(1.0, 0.20, 0.40, 0.72))
		idx += 1

	# Inter-chain cross-beta amyloid H-bond ladders across stacked 2BEG layers
	if sim.is_amyloid:
		var inv_hero := sim.hero_align_basis.inverse()
		var step_v := inv_hero * sim.fibril_step_vec
		var layer_pos := {}
		layer_pos[0] = []
		for i in range(sim.n_res):
			layer_pos[0].append(hero_beads[i].position)
		for k in range(1, ProteinSim.ENSEMBLE_COUNT):
			var layer := sim.chain_amyloid_layer[k]
			if layer > 0 and sim.chain_dock_blend[k] > 0.7:
				var rel_rot := inv_hero * sim.chain_align_basis[k]
				var pts := []
				for i in range(sim.n_res):
					pts.append(step_v * float(layer) + rel_rot * sim.get_chain_pos(k, i))
				layer_pos[layer] = pts
		for layer in range(1, sim.fibril_stack_count):
			if layer_pos.has(layer) and layer_pos.has(layer - 1):
				var cur: Array = layer_pos[layer]
				var prev: Array = layer_pos[layer - 1]
				for i in range(0, sim.n_res, 2):
					if idx >= mm.instance_count:
						break
					mm.set_instance_transform(idx, _bond_transform(prev[i], cur[i]))
					mm.set_instance_color(idx, Color(1.0, 0.72, 0.28, 0.65))
					idx += 1

	while idx < mm.instance_count:
		mm.set_instance_transform(idx, Transform3D(Basis.IDENTITY.scaled(Vector3.ZERO), Vector3.ZERO))
		idx += 1

func _render_ensemble() -> void:
	var bmm := ensemble_beads_mm.multimesh
	var cmm := ensemble_bonds_mm.multimesh
	var b_idx := 0
	var c_idx := 0
	var inv_hero := sim.hero_align_basis.inverse()
	var step_v := inv_hero * sim.fibril_step_vec

	# 7 cleanly spaced arc positions around Hero (or docked onto 2BEG cross-beta fibril stack!)
	for k in range(1, ProteinSim.ENSEMBLE_COUNT):
		var t := float(k - 1) / float(maxi(1, ProteinSim.ENSEMBLE_COUNT - 2))
		var ang := lerpf(-2.45, -0.75, t) if k <= 4 else lerpf(1.75, 2.75, (t - 0.5) * 2.0)
		var slot_center := Vector3(cos(ang) * 16.5 - 1.5, sin(float(k) * 1.3) * 3.5, sin(ang) * 14.5)
		var chap_center := chaperone_root.position + Vector3(0.0, 1.6, 0.0)
		var blend := sim.chain_chap_blend[k]
		var center := slot_center.lerp(chap_center, blend)

		if sim.whole_cell_enabled:
			var p_blend := sim.chain_prot_blend[k]
			if p_blend > 0.01:
				center = center.lerp(proteasome_root.position, p_blend)
			var eff_n := sim.chain_extruded_len[k] if k < sim.chain_extruded_len.size() else sim.n_res
			if eff_n < sim.n_res:
				var ribo_b := 1.0 - float(eff_n) / float(maxi(1, sim.n_res))
				center = center.lerp(ribosome_root.position + Vector3(3.0, -0.3, 0.0), ribo_b * 0.75)

		var dock_b := sim.chain_dock_blend[k] if (sim.is_amyloid and sim.chain_amyloid_layer[k] > 0) else 0.0
		var layer := sim.chain_amyloid_layer[k]
		var fibril_center := step_v * float(maxi(0, layer))
		center = center.lerp(fibril_center, dock_b)

		var chain_scale := lerpf(0.44, 1.0, dock_b)
		var rel_rot := Basis.IDENTITY.slerp(inv_hero * sim.chain_align_basis[k], dock_b)

		var col := Color(0.18, 0.84, 0.95)
		if sim.is_amyloid and layer > 0:
			col = Color(0.95, 0.28, 0.62)
		elif sim.whole_cell_enabled and sim.chain_prot_blend[k] > 0.2:
			col = Color(0.86, 0.36, 0.98)
		elif blend > 0.2:
			col = Color(0.28, 0.98, 0.68)
		elif sim.chain_trapped[k]:
			col = Color(0.96, 0.24, 0.46)
		elif sim.sheets.size() > 0:
			col = Color(0.68, 0.40, 0.98)

		var prev_p := Vector3.ZERO
		var eff_len := sim.chain_extruded_len[k] if (sim.whole_cell_enabled and k < sim.chain_extruded_len.size()) else sim.n_res
		for i in range(sim.n_res):
			var local_p := rel_rot * (sim.get_chain_pos(k, i) * chain_scale)
			var p := center + local_p
			var vis_s := 1.0 if i < eff_len else 0.0
			if b_idx < bmm.instance_count:
				var bead_s := lerpf(1.0, 1.45, dock_b) * vis_s
				bmm.set_instance_transform(b_idx, Transform3D(Basis.IDENTITY.scaled(Vector3(bead_s, bead_s, bead_s)), p))
				bmm.set_instance_color(b_idx, col)
				b_idx += 1
			if i > 0 and c_idx < cmm.instance_count:
				if i < eff_len:
					cmm.set_instance_transform(c_idx, _bond_transform(prev_p, p))
				else:
					cmm.set_instance_transform(c_idx, Transform3D(Basis.IDENTITY.scaled(Vector3.ZERO), p))
				cmm.set_instance_color(c_idx, col * 0.88)
				c_idx += 1
			prev_p = p

	while b_idx < bmm.instance_count:
		bmm.set_instance_transform(b_idx, Transform3D(Basis.IDENTITY.scaled(Vector3.ZERO), Vector3.ZERO))
		b_idx += 1
	while c_idx < cmm.instance_count:
		cmm.set_instance_transform(c_idx, Transform3D(Basis.IDENTITY.scaled(Vector3.ZERO), Vector3.ZERO))
		c_idx += 1

func _render_chaperone() -> void:
	chaperone_root.visible = sim.chaperone_enabled
	groes_lid.position.y = lerpf(7.6, 4.7, sim.chaperone_lid_closed)

	match sim.chaperone_stage:
		ProteinSim.ChaperoneStage.CHAP_UNFOLDING_HYDROPHOBIC:
			# Hydrophobic binding & ATP power stroke (warm amber + gold ATP burst)
			groel_cis_mat.albedo_color = Color(0.95, 0.56, 0.16, 0.54)
			groel_cis_mat.emission = Color(0.95, 0.45, 0.10)
			groel_cis_mat.emission_energy_multiplier = 0.85
			groel_atp_ring_mat.emission_energy_multiplier = 1.65
			groes_lid_mat.albedo_color = Color(0.92, 0.65, 0.22, 0.48)
		ProteinSim.ChaperoneStage.CHAP_REFOLDING_HYDROPHILIC:
			# Hydrophilic Anfinsen cage (radiant emerald-cyan)
			groel_cis_mat.albedo_color = Color(0.14, 0.90, 0.66, 0.52)
			groel_cis_mat.emission = Color(0.12, 0.85, 0.62)
			groel_cis_mat.emission_energy_multiplier = 0.95
			groel_atp_ring_mat.emission_energy_multiplier = 0.85
			groes_lid_mat.albedo_color = Color(0.18, 0.92, 0.72, 0.52)
		_:
			groel_cis_mat.albedo_color = Color(0.14, 0.68, 0.62, 0.46)
			groel_cis_mat.emission = Color(0.10, 0.55, 0.48)
			groel_cis_mat.emission_energy_multiplier = 0.35
			groel_atp_ring_mat.emission_energy_multiplier = 0.40
			groes_lid_mat.albedo_color = Color(0.22, 0.82, 0.74, 0.42)

func _render_whole_cell_organelles() -> void:
	var vis := sim.whole_cell_enabled
	ribosome_root.visible = vis
	proteasome_root.visible = vis
	mito_root.visible = vis
	if not vis:
		return
	var wc := sim.whole_cell
	var atp_t := clampf((wc.atp_mm - 0.5) / 3.2, 0.0, 1.0)
	var m_col := Color(0.95, 0.22, 0.35, 0.72).lerp(Color(0.16, 0.95, 0.62, 0.78), atp_t)
	mito_ring_mat.albedo_color = m_col
	mito_ring_mat.emission = Color(m_col.r, m_col.g, m_col.b)
	mito_ring_mat.emission_energy_multiplier = 0.25 + 1.15 * atp_t
	mito_root.rotation.y += 0.004

	if wc.proteasome_clog_frac >= 0.40:
		prot_barrel_mat.albedo_color = Color(0.96, 0.32, 0.20, 0.75)
		prot_barrel_mat.emission = Color(0.95, 0.24, 0.14)
		prot_barrel_mat.emission_energy_multiplier = 0.95
	elif wc.proteasome_stage == WholeCellCA.ProtStage.PROT_TRANSLOCATING:
		prot_barrel_mat.albedo_color = Color(0.86, 0.32, 0.98, 0.78)
		prot_barrel_mat.emission = Color(0.85, 0.28, 0.98)
		prot_barrel_mat.emission_energy_multiplier = 1.15
	else:
		prot_barrel_mat.albedo_color = Color(0.56, 0.28, 0.92, 0.65)
		prot_barrel_mat.emission = Color(0.48, 0.22, 0.86)
		prot_barrel_mat.emission_energy_multiplier = 0.45

	ribo_mat.emission_energy_multiplier = 0.35 + 0.35 * wc.ribosome_rate

func _render_hydration() -> void:
	var mm := hydration_mm.multimesh
	var stride := QuantumLattice.HYDRATION_COUNT / HYDRATION_VIS_COUNT
	for i in range(HYDRATION_VIS_COUNT):
		var q_idx := i * stride
		var e := float(sim.lattice.get_hydration_energy(q_idx)) / 1023.0
		var ax := float(sim.lattice.get_amp_x(q_idx)) / 127.0
		var a1 := float(q_idx) * 2.39996 + ax * 0.08
		var a2 := float(q_idx % 97) * 0.0647
		var r := 10.5 + 9.0 * e
		var pos := Vector3(cos(a1) * cos(a2) * r, sin(a2) * r * 0.72, sin(a1) * cos(a2) * r)
		mm.set_instance_transform(i, Transform3D(Basis.IDENTITY, pos))
		mm.set_instance_color(i, Color(0.18 + 0.42 * e, 0.62 + 0.32 * e, 1.0, 0.30))

func _update_hud() -> void:
	var mode_tag := "DE NOVO (Seq->Contact FiberBrain, 0 PDB priors)" if sim.de_novo_mode else "Force-Law Pure-Int: R2=%.4f | Cos=%.4f | Teacher OFF" % [
		sim.brain_r2, sim.brain_cos
	]
	if sim.de_novo_mode and sim.contact_brain_loaded:
		var test_auc := float(sim.contact_brain_metrics.get("test_roc_all", 0.0))
		mode_tag = "DE NOVO (Seq->Contact FiberBrain) | TestAUC=%.3f | Top-L/2=%.0f%% (ML %.0f%%)" % [
			test_auc, sim.dn_prec_l2_all * 100.0, sim.dn_prec_l2_ml * 100.0
		]
	var left_wc := ""
	var right_wc := ""
	if sim.whole_cell_enabled:
		var wc := sim.whole_cell
		var osc_tag := "OSC" if wc.mito_osc_enabled else "STEADY"
		left_wc = "\nATP: %.2f mM (%s) | Ribo: %.2fx (Syn %d) | 26S Prot: %.2fx (Clog %.0f%%, Del %d)" % [
			wc.atp_mm, osc_tag, wc.ribosome_rate, wc.ribosome_synthesized_count,
			wc.proteasome_rate, wc.proteasome_clog_frac * 100.0, wc.proteasome_degraded_count
		]
		var state_tag := "COLLAPSED!" if wc.amyloid_collapsed else ("CRITICAL" if wc.load_lambda > 0.95 else "HOMEOSTASIS")
		right_wc = "\nLoad Lambda=%.2f | Misfold=%.2f uM | Amyloid=%.2f uM [%s]" % [
			wc.load_lambda, wc.misfolded_pool_um, wc.fibril_mass_um, state_tag
		]

	hud_left_label.text = "FIBERFOLD | 50,000 QNeurons (Packed 8B) | %.1f FPS (%.2f ms/step)\n%s%s" % [
		Engine.get_frames_per_second(), sim.last_step_ms, mode_tag, left_wc
	]
	var extra_info := ""
	if sim.de_novo_mode:
		extra_info = "Seq-Pred Contacts: %d | Ensemble Rg=%.2f A | GroEL: %s (%d)" % [
			sim.dn_pred_contact_count, sim.chain_rg[1], sim.get_chaperone_stage_name(), sim.rescues_count
		]
	elif sim.is_amyloid:
		extra_info = "Fibril Stack: %d/%d (%.2f A cross-beta) | GroEL: %s (%d)" % [
			sim.fibril_stack_count, ProteinSim.ENSEMBLE_COUNT, sim.fibril_spacing_a,
			sim.get_chaperone_stage_name(), sim.rescues_count
		]
	else:
		extra_info = "Ensemble: %.0f%% Native | %.0f%% Trapped | GroEL: %s (%d rescued)" % [
			sim.native_pct, sim.trapped_pct, sim.get_chaperone_stage_name(), sim.rescues_count
		]
	hud_right_label.text = "%s (%d res) | Hero Rg: %.2f A (PDB: %.2f A) | RMSD: %.2f A | Q: %.0f%%\n%s%s" % [
		sim.current_id, sim.n_res, sim.hero_rg, sim.target_rg, sim.hero_rmsd, sim.hero_q * 100.0, extra_info, right_wc
	]
	btn_whole_cell.text = "W: Whole-Cell " + ("ON" if sim.whole_cell_enabled else "OFF")
	btn_mito_osc.text = "M: Mito Osc " + ("ON" if sim.whole_cell.mito_osc_enabled else "OFF")
	btn_ribo.text = "E: Ribo %.1fx" % sim.whole_cell.ribosome_rate
	btn_prot.text = "U: Prot %.2fx" % sim.whole_cell.proteasome_rate
	btn_denovo.text = "D: De Novo " + ("ON" if sim.de_novo_mode else "OFF")
	btn_ghost.text = "G: Ghost " + ("ON" if show_pdb_ghost else "OFF")
	btn_chap.text = "C: Chaperone " + ("ON" if sim.chaperone_enabled else "OFF")
	btn_heat.text = "H: Stress (%d)" % sim.thermal_stress
	btn_prion.text = "P: Prion " + ("ON" if sim.prion_seed else "OFF")
	btn_hyd.text = "F: Hydration " + ("ON" if show_hydration else "OFF")
