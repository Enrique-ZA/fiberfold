class_name WholeCellCA
extends RefCounted

## Coupled Intracellular Whole-Cell Cellular Automaton Module
## Connects 4 specialized QNeuron partitions inside QuantumLattice (50,000 QNeurons):
##   1. Mitochondrial Network CA [42,000 .. 43,999] -> Cytosolic ATP (steady or ROS-coupled oscillations)
##   2. 80S Ribosome Extrusion CA [44,000 .. 44,999] -> Co-translational nascent chain synthesis & misfold flux
##   3. 26S Proteasome CA        [45,000 .. 45,999] -> ATP-gated degradation & oligomeric clogging
##   4. GroEL/GroES Chaperone CA [48,500 .. 49,999] -> ATP-gated folding rescue & fibril disaggregation
## Coupled to Knowles/Oosawa primary + autocatalytic secondary amyloid nucleation kinetics.

enum ProtStage {
	PROT_IDLE = 0,
	PROT_RECOGNIZING_UB = 1,
	PROT_TRANSLOCATING = 2,
	PROT_RECYCLING = 3
}

# Biophysical rate constants calibrated for [0.15 .. 5.0] mM cytosolic ATP
const BASE_SYNTH_FLUX := 0.38      # uM/tick baseline proteome synthesis rate at ribo=1.0
const BASE_CHAP_CAP := 0.090       # uM/tick max chaperone clearance at chap=1.0
const BASE_PROT_CAP := 0.100       # uM/tick max 26S proteasome clearance at prot=1.0
const KM_CLEAR := 0.26             # uM Michaelis-Menten half-saturation of clearance machinery
const C_CRIT_UM := 2.25            # uM critical soluble misfolded concentration for amyloid nucleation
const KM_ATP_CHAP := 0.85          # mM GroEL/Hsp70 ATPase Km
const KM_ATP_PROT := 1.15          # mM 26S proteasome 19S AAA+ ATPase Km
const K_CLOG_OLIG := 0.42          # uM oligomer concentration for 50% proteasome gate clogging
const K_OLIG_FORM := 0.032         # oligomer formation rate above critical concentration
const K_OLIG_DECAY := 0.016        # oligomer clearance / fibril incorporation
const K_NUC_PRIM := 0.018          # primary nucleation k_n above C_CRIT_UM
const K_NUC_SEC := 0.0085          # surface-catalyzed secondary nucleation k_2 (Knowles)
const K_ELONG := 0.0045            # fibril elongation k_+
const K_DISAGG := 0.022            # high-ATP chaperone + autophagy fibril clearance

# External control parameters
var ribosome_rate: float = 1.0     # 0.6 (slowdown/paused), 1.0 (phys), 1.8 (hyper-translation)
var proteasome_rate: float = 1.0   # 0.25 (inhibited/aged), 0.6, 1.0 (healthy), 1.5 (upregulated)
var chaperone_rate: float = 1.0    # 0.25 .. 2.0
var mito_osc_enabled: bool = false
var mito_mean_atp_target: float = 3.2
var mito_osc_amp: float = 1.45
var mito_osc_period_ticks: int = 240

# Dynamic bioenergetic & organelle CA state
var atp_mm: float = 3.2
var mito_delta_psi: float = 0.92
var ros_load: float = 0.10
var mito_lattice_mod: float = 0.0

var proteasome_stage: int = ProtStage.PROT_IDLE
var proteasome_target_chain: int = -1
var proteasome_stage_ticks: int = 0
var proteasome_clog_frac: float = 0.0
var proteasome_degraded_count: int = 0
var ribosome_synthesized_count: int = 0

# Coupled mesoscopic proteostasis pool & amyloid nucleation variables
var misfolded_pool_um: float = 0.25
var oligomer_conc_um: float = 0.02
var fibril_mass_um: float = 0.0
var load_lambda: float = 0.35
var nucleation_events: int = 0
var amyloid_collapsed: bool = false

# Telemetry accumulators
var ticks: int = 0
var atp_sum: float = 0.0
var atp_min: float = 99.0
var atp_max: float = 0.0

var _mito_cursor: int = 0
var _ribo_cursor: int = 0
var _prot_cursor: int = 0

func reset_state(initial_fibril: float = 0.0) -> void:
	atp_mm = clampf(mito_mean_atp_target, 0.2, 5.0)
	mito_delta_psi = 0.92
	ros_load = 0.10
	proteasome_stage = ProtStage.PROT_IDLE
	proteasome_target_chain = -1
	proteasome_stage_ticks = 0
	proteasome_clog_frac = 0.0
	proteasome_degraded_count = 0
	ribosome_synthesized_count = 0
	misfolded_pool_um = 0.25
	oligomer_conc_um = 0.02
	fibril_mass_um = initial_fibril
	load_lambda = 0.35
	nucleation_events = 0
	amyloid_collapsed = initial_fibril >= 1.5
	ticks = 0
	atp_sum = 0.0
	atp_min = 99.0
	atp_max = 0.0

func get_atp_chap_factor() -> float:
	return atp_mm / (atp_mm + KM_ATP_CHAP)

func get_atp_prot_factor() -> float:
	return atp_mm / (atp_mm + KM_ATP_PROT)

func get_mean_atp() -> float:
	return (atp_sum / float(ticks)) if ticks > 0 else atp_mm

func get_proteasome_stage_name() -> String:
	if proteasome_clog_frac >= 0.45:
		return "CLOGGED (%.0f%%)" % (proteasome_clog_frac * 100.0)
	match proteasome_stage:
		ProtStage.PROT_IDLE: return "IDLE"
		ProtStage.PROT_RECOGNIZING_UB: return "UB-BIND #%d" % proteasome_target_chain
		ProtStage.PROT_TRANSLOCATING: return "DEGRADING #%d" % proteasome_target_chain
		ProtStage.PROT_RECYCLING: return "RECYCLING"
	return "IDLE"

func step(
	lattice: QuantumLattice,
	trapped_frac: float,
	thermal_stress: int,
	is_amyloid: bool,
	chap_active: bool
) -> void:
	ticks += 1

	# 1. Step Mitochondrial, Ribosome & Proteasome QNeuron slices inside the 50,000-QNeuron lattice
	var mito_sensor_x := clampi(int((ros_load - 0.18) * 110.0) + (thermal_stress - 1) * 10, -120, 120)
	var mito_sensor_y := clampi(int(sin(TAU * float(ticks) / float(maxi(1, mito_osc_period_ticks))) * 80.0), -120, 120) if mito_osc_enabled else 20
	for _i in range(24):
		var q := QuantumLattice.MITO_BASE + (_mito_cursor % QuantumLattice.MITO_COUNT)
		lattice.step_neuron(q, mito_sensor_x, mito_sensor_y, -1 if ros_load > 0.5 else 0)
		_mito_cursor += 1
	for _i in range(12):
		var qr := QuantumLattice.RIBO_BASE + (_ribo_cursor % QuantumLattice.RIBO_COUNT)
		lattice.step_neuron(qr, clampi(int((ribosome_rate - 1.0) * 90.0), -120, 120), 0, 0)
		_ribo_cursor += 1
		var qp := QuantumLattice.PROT_BASE + (_prot_cursor % QuantumLattice.PROT_COUNT)
		lattice.step_neuron(qp, clampi(int((0.5 - proteasome_clog_frac) * 100.0), -120, 120), 0, -1 if proteasome_clog_frac > 0.4 else 0)
		_prot_cursor += 1

	var mito_ax := lattice.get_slice_mean_amp_x(QuantumLattice.MITO_BASE, QuantumLattice.MITO_COUNT, 64)
	mito_lattice_mod = float(mito_ax) / 127.0 * 0.04

	# 2. Mitochondrial ROS-coupled ATP dynamics (steady or Aon-Cortassa-O'Rourke oscillations)
	ros_load = clampf(
		lerpf(ros_load, 0.08 + 0.18 * (misfolded_pool_um / C_CRIT_UM) + 0.25 * minf(1.5, fibril_mass_um), 0.04),
		0.05, 1.0
	)
	var wave := 0.0
	if mito_osc_enabled:
		wave = mito_osc_amp * sin(TAU * float(ticks) / float(maxi(1, mito_osc_period_ticks)))
	var atp_burn := 0.04 * (ribosome_rate - 1.0) + (0.04 if chap_active else 0.0) + (0.05 if proteasome_stage == ProtStage.PROT_TRANSLOCATING else 0.0)
	var target_atp := clampf(mito_mean_atp_target + wave + mito_lattice_mod - atp_burn, 0.20, 4.95)
	atp_mm = clampf(lerpf(atp_mm, target_atp, 0.35), 0.15, 5.0)
	mito_delta_psi = clampf(0.18 + 0.22 * atp_mm, 0.10, 1.0)

	atp_sum += atp_mm
	if atp_mm < atp_min:
		atp_min = atp_mm
	if atp_mm > atp_max:
		atp_max = atp_mm

	# 3. ATP-gated clearance capacity & Proteasome oligomeric clogging
	var f_chap := get_atp_chap_factor()
	var f_prot := get_atp_prot_factor()
	proteasome_clog_frac = clampf(oligomer_conc_um / (oligomer_conc_um + K_CLOG_OLIG), 0.0, 0.88)

	var p_err := 0.14 * (0.55 + 0.45 * pow(ribosome_rate, 1.35)) \
		* (1.0 + 0.25 * float(maxi(0, thermal_stress - 1))) \
		* (1.25 if is_amyloid else 1.0)
	var flux_misfold := ribosome_rate * p_err * BASE_SYNTH_FLUX + 0.024 * trapped_frac

	var r_chap := chaperone_rate * f_chap * BASE_CHAP_CAP
	var r_prot := proteasome_rate * f_prot * (1.0 - proteasome_clog_frac) * BASE_PROT_CAP
	var r_total := maxf(0.005, r_chap + r_prot)
	load_lambda = flux_misfold / r_total

	# 4. Soluble misfolded pool, prefibrillar oligomers, and Knowles primary + secondary nucleation
	var clear_flux := r_total * (misfolded_pool_um / (misfolded_pool_um + KM_CLEAR))
	var excess := maxf(0.0, misfolded_pool_um - C_CRIT_UM)
	var prim_nuc := K_NUC_PRIM * excess * excess
	var olig_prod := K_OLIG_FORM * (excess * 0.85 + 0.18 * misfolded_pool_um * fibril_mass_um)
	var sec_nuc := K_NUC_SEC * misfolded_pool_um * misfolded_pool_um * fibril_mass_um
	var elong := K_ELONG * misfolded_pool_um * fibril_mass_um
	var disagg := K_DISAGG * chaperone_rate * f_chap * (0.4 + 0.6 * proteasome_rate * f_prot) * fibril_mass_um

	var prev_fibril := fibril_mass_um
	misfolded_pool_um = clampf(misfolded_pool_um + flux_misfold - clear_flux - 0.5 * prim_nuc - 0.3 * elong, 0.02, 12.0)
	oligomer_conc_um = clampf(oligomer_conc_um + olig_prod + 0.35 * sec_nuc - K_OLIG_DECAY * (1.0 + proteasome_rate * f_prot) * oligomer_conc_um, 0.0, 6.0)
	fibril_mass_um = clampf(fibril_mass_um + prim_nuc + sec_nuc + elong - disagg, 0.0, 12.0)

	if prev_fibril < 0.15 and fibril_mass_um >= 0.15:
		nucleation_events += 1
	amyloid_collapsed = fibril_mass_um >= 1.5
