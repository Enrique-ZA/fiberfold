class_name SeqFeatures
extends RefCounted

## 100% Pure-Sequence 24-Feature Q7 Extractor for Sequence-to-Contact FiberBrain.
## Bit-exact GDScript port of extract_pair_features_q7() in tools/train_contact_brain.c.
## Strictly primary-sequence only — zero PDB coordinate leakage!

const HELIX_WHEEL_COS18: Array[int] = [
	127, -22, -119, 64, 97, -97, -64, 119, 22, -127, 22, 119, -64, -97, 97, 64, -119, -22
]

# [hydro, chg, arom, is_cys, is_pg, p_helix, p_sheet, p_turn]
const AA_PROPS_TABLE: Dictionary = {
	"I": [126,  0, 0, 0, 0,  16,  120, -106],
	"V": [118,  0, 0, 0, 0,  12,  126, -100],
	"L": [106,  0, 0, 0, 0,  42,   60,  -82],
	"F": [ 78,  0, 1, 0, 0,  26,   76,  -80],
	"C": [ 70,  0, 0, 1, 0, -60,   38,   38],
	"M": [ 53,  0, 0, 0, 0,  90,   10,  -80],
	"A": [ 50,  0, 0, 0, 0,  84,  -34,  -68],
	"G": [-11,  0, 0, 0, 1, -86,  -50,  112],
	"T": [-20,  0, 0, 0, 0, -34,   38,   -8],
	"S": [-22,  0, 0, 0, 0, -46,  -50,   86],
	"W": [-25,  0, 1, 0, 0,  16,   74,   -8],
	"Y": [-36,  0, 1, 0, 0, -62,   94,   28],
	"P": [-45,  0, 0, 0, 1, -86,  -90,  104],
	"H": [-90,  0, 0, 0, 0,   0,  -26,  -10],
	"E": [-98, -1, 0, 0, 0, 102, -126,  -52],
	"Q": [-98,  0, 0, 0, 0,  22,   20,   -4],
	"D": [-98, -1, 0, 0, 0,   2,  -92,   92],
	"N": [-98,  0, 0, 0, 0, -66,  -22,  112],
	"K": [-109, 1, 0, 0, 0,  32,  -52,    2],
	"R": [-126, 1, 0, 0, 0,  -4,  -14,  -10]
}

const DEFAULT_AA_PROPS: Array[int] = [0, 0, 0, 0, 0, 0, 0, 0]

static func build_seq_cache(sequence: String) -> Dictionary:
	var n := sequence.length()
	var hydro := PackedInt32Array(); hydro.resize(n)
	var chg := PackedInt32Array(); chg.resize(n)
	var arom := PackedInt32Array(); arom.resize(n)
	var cys := PackedInt32Array(); cys.resize(n)
	var pg := PackedInt32Array(); pg.resize(n)
	var p_hel := PackedInt32Array(); p_hel.resize(n)
	var p_sh := PackedInt32Array(); p_sh.resize(n)
	var p_trn := PackedInt32Array(); p_trn.resize(n)
	for r in range(n):
		var aa := sequence.substr(r, 1)
		var p: Array = AA_PROPS_TABLE.get(aa, DEFAULT_AA_PROPS)
		hydro[r] = p[0]; chg[r] = p[1]; arom[r] = p[2]; cys[r] = p[3]
		pg[r] = p[4]; p_hel[r] = p[5]; p_sh[r] = p[6]; p_trn[r] = p[7]
	return {
		"n": n, "hydro": hydro, "chg": chg, "arom": arom,
		"cys": cys, "pg": pg, "p_hel": p_hel, "p_sh": p_sh, "p_trn": p_trn
	}

@warning_ignore("integer_division")
static func extract_pair_features_from_cache(c: Dictionary, i: int, j: int, out_q7: PackedInt32Array) -> void:
	var n: int = c["n"]
	var hydro: PackedInt32Array = c["hydro"]
	var chg: PackedInt32Array = c["chg"]
	var arom: PackedInt32Array = c["arom"]
	var cys: PackedInt32Array = c["cys"]
	var pg: PackedInt32Array = c["pg"]
	var p_hel: PackedInt32Array = c["p_hel"]
	var p_sh: PackedInt32Array = c["p_sh"]
	var p_trn: PackedInt32Array = c["p_trn"]

	var sep := j - i
	var nm1 := (n - 1) if n > 1 else 1
	out_q7[0] = 120 if sep == 3 else -60
	out_q7[1] = 120 if sep == 4 else -60
	out_q7[2] = 120 if sep == 5 else -60
	out_q7[3] = 120 if (sep >= 6 and sep <= 11) else -60
	out_q7[4] = 120 if sep >= 12 else -60
	var log_sep := 120 - ((sep * 8) if sep <= 12 else (96 + ((sep - 12) * 140) / 80))
	out_q7[5] = clampi(log_sep, -127, 120)
	out_q7[6] = clampi(127 - (sep * 254) / nm1, -127, 127)

	var d_term_i := i if i < (n - 1 - i) else (n - 1 - i)
	var d_term_j := j if j < (n - 1 - j) else (n - 1 - j)
	var min_term := d_term_i if d_term_i < d_term_j else d_term_j
	var half_n := (n / 2) if n > 4 else 2
	out_q7[7] = clampi((min_term * 254) / half_n - 64, -127, 127)

	out_q7[8] = clampi((hydro[i] + hydro[j]) / 2, -127, 127)
	out_q7[9] = clampi(hydro[i] if hydro[i] < hydro[j] else hydro[j], -127, 127)

	var sum_hi := 0; var cnt_hi := 0; var sum_he_i := 0; var sum_sh_i := 0
	for d in range(-2, 3):
		var ri := i + d
		if ri >= 0 and ri < n:
			sum_hi += hydro[ri]
			sum_he_i += p_hel[ri]
			sum_sh_i += p_sh[ri]
			cnt_hi += 1
	var win_h_i := sum_hi / cnt_hi
	var win_he_i := sum_he_i / cnt_hi
	var win_sh_i := sum_sh_i / cnt_hi

	var sum_hj := 0; var cnt_hj := 0; var sum_he_j := 0; var sum_sh_j := 0
	for d in range(-2, 3):
		var rj := j + d
		if rj >= 0 and rj < n:
			sum_hj += hydro[rj]
			sum_he_j += p_hel[rj]
			sum_sh_j += p_sh[rj]
			cnt_hj += 1
	var win_h_j := sum_hj / cnt_hj
	var win_he_j := sum_he_j / cnt_hj
	var win_sh_j := sum_sh_j / cnt_hj

	out_q7[10] = clampi(win_h_i if win_h_i < win_h_j else win_h_j, -127, 127)
	out_q7[11] = clampi((win_h_i + win_h_j) / 2, -127, 127)
	out_q7[12] = (chg[i] * (-chg[j])) * 110
	out_q7[13] = (arom[i] + arom[j]) * 60 - 40
	out_q7[14] = 127 if (cys[i] != 0 and cys[j] != 0) else -20

	out_q7[15] = clampi(win_he_i, -127, 127)
	out_q7[16] = clampi(win_he_j, -127, 127)
	out_q7[17] = clampi(win_sh_i, -127, 127)
	out_q7[18] = clampi(win_sh_j, -127, 127)

	var mid := (i + j) / 2
	var mid_trn := 0; var mid_cnt := 0
	for d in range(-2, 3):
		var rm := mid + d
		if rm >= 0 and rm < n:
			mid_trn += p_trn[rm]
			mid_cnt += 1
	out_q7[19] = clampi(mid_trn / mid_cnt, -127, 127)

	var pg_sum := 0; var bet_cnt := 0
	for r in range(i + 1, j):
		pg_sum += pg[r]
		bet_cnt += 1
	var pg_pct := ((pg_sum * 240) / bet_cnt - 45) if bet_cnt > 0 else -45
	out_q7[20] = clampi(pg_pct, -127, 127)

	var ap_sum := 0; var ap_cnt := 0
	for d in range(-2, 3):
		var ri := i + d; var rj := j - d
		if ri >= 0 and ri < n and rj >= 0 and rj < n and rj - ri >= 2:
			var hb := ((hydro[ri] * hydro[rj]) >> 7) if (hydro[ri] > 0 and hydro[rj] > 0) else -15
			var sh := (p_sh[ri] + p_sh[rj]) >> 1
			ap_sum += hb + (sh >> 1)
			ap_cnt += 1
	out_q7[21] = clampi((ap_sum / ap_cnt) if ap_cnt > 0 else 0, -127, 127)

	var pa_sum := 0; var pa_cnt := 0
	for d in range(-2, 3):
		var ri := i + d; var rj := j + d
		if ri >= 0 and ri < n and rj >= 0 and rj < n and rj - ri >= 2:
			var hb := ((hydro[ri] * hydro[rj]) >> 7) if (hydro[ri] > 0 and hydro[rj] > 0) else -15
			var sh := (p_sh[ri] + p_sh[rj]) >> 1
			pa_sum += hb + (sh >> 1)
			pa_cnt += 1
	out_q7[22] = clampi((pa_sum / pa_cnt) if pa_cnt > 0 else 0, -127, 127)

	var hel_mean := (win_he_i + win_he_j) / 2
	var hel_clamp := hel_mean if hel_mean > -40 else -40
	var hw := (HELIX_WHEEL_COS18[sep % 18] * (64 + hel_clamp)) >> 7
	out_q7[23] = clampi(hw, -127, 127)

static func extract_pair_features_q7(sequence: String, i: int, j: int, out_q7: PackedInt32Array) -> void:
	var cache := build_seq_cache(sequence)
	extract_pair_features_from_cache(cache, i, j, out_q7)
