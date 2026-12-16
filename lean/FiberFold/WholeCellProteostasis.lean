import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set

namespace FiberFold

noncomputable def f_atp (Km : ℝ) (a : ℝ) : ℝ := a / (a + Km)

def KM_ATP_CHAP : ℝ := 0.85

def KM_ATP_PROT : ℝ := 1.15

theorem f_atp_strictMono {Km : ℝ} (hKm : 0 < Km) :
    StrictMonoOn (f_atp Km) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  unfold f_atp
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem f_atp_strictConcave {Km : ℝ} (hKm : 0 < Km) :
    StrictConcaveOn ℝ (Set.Ioi 0) (f_atp Km) := by
  constructor
  · exact convex_Ioi 0
  · intro x hx y hy hxy a b ha hb hab
    have hx0 : 0 < x := hx
    have hy0 : 0 < y := hy
    have hdx : 0 < x + Km := by linarith
    have hdy : 0 < y + Km := by linarith
    have hdz : 0 < a * x + b * y + Km := by
      have : 0 < a * x := mul_pos ha hx0
      have : 0 ≤ b * y := le_of_lt (mul_pos hb hy0)
      linarith
    unfold f_atp
    simp only [smul_eq_mul]
    rw [← sub_pos]
    field_simp
    have hsq : 0 < (x - y) ^ 2 := by
      apply sq_pos_of_ne_zero
      exact sub_ne_zero.mpr hxy
    have hprod : 0 < Km * a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos (mul_pos hKm ha) hb) hsq
    have hfac : (a * x + b * y) * (x + Km) * (y + Km)
        - (a * x + b * y + Km) * (a * x * (y + Km) + b * y * (x + Km))
        = Km * a * b * (x - y) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']
      ring
    nlinarith [hfac, hprod]

theorem jensen_atp_penalty {Km : ℝ} (hKm : 0 < Km) {n : Nat} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (hpos : ∀ i, 0 < a i)
    (hnc : ∃ i j, a i ≠ a j) :
    (∑ i, f_atp Km (a i)) / n < f_atp Km ((∑ i, a i) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h := f_atp_strictConcave (Km := Km) hKm
  have hj := h.lt_map_sum (t := Finset.univ) (w := fun _ : Fin n => (1 : ℝ) / n)
    (p := a)
    (by intro i _; positivity)
    (by
      rw [Finset.sum_const, Finset.card_fin]
      simp only [nsmul_eq_mul]
      field_simp)
    (by intro i _; exact hpos i)
    (by
      obtain ⟨i, j, hij⟩ := hnc
      exact ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hij⟩)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
  simpa [div_eq_mul_inv, mul_comm] using hj

noncomputable def protStep (K R Φ m : ℝ) : ℝ :=
  max 0 (m + Φ - R * m / (m + K))

noncomputable def protSeq (K R Φ : ℝ) : ℝ → Nat → ℝ
  | m0, 0 => m0
  | m0, t + 1 => protStep K R Φ (protSeq K R Φ m0 t)

theorem prot_drift_mono {K R c m : ℝ} (hK : 0 < K) (hc : 0 < c)
    (hm0 : 0 ≤ m) (hm : m ≤ c) (hstep : R / K ≤ 1) :
    m - R * m / (m + K) ≤ c - R * c / (c + K) := by
  have hRleK : R ≤ K := by
    have := (div_le_iff₀ hK).mp hstep
    linarith
  have hden : 0 < (c + K) * (m + K) := by positivity
  have hRK : R * K ≤ (c + K) * (m + K) := by
    have hKK : K * K ≤ (c + K) * (m + K) := by nlinarith
    nlinarith
  have hfrac : R * K / ((c + K) * (m + K)) ≤ 1 := by
    rw [div_le_one hden]
    exact hRK
  have hkey : c - R * c / (c + K) - (m - R * m / (m + K))
      = (c - m) * (1 - R * K / ((c + K) * (m + K))) := by
    field_simp
    ring
  have hnonneg : 0 ≤ (c - m) * (1 - R * K / ((c + K) * (m + K))) := by
    apply mul_nonneg (by linarith)
    linarith
  linarith

theorem protStep_le {K R Φ c m : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hc : 0 < c) (hΛ : Φ / R < c / (c + K)) (hstep : R / K ≤ 1)
    (hm0 : 0 ≤ m) (hm : m ≤ c) : protStep K R Φ m ≤ c := by
  unfold protStep
  apply max_le hc.le
  have hmono := prot_drift_mono hK hc hm0 hm hstep
  have hΦlt : Φ < R * c / (c + K) := by
    have h := (div_lt_iff₀ hR).mp hΛ
    have h' : c / (c + K) * R = R * c / (c + K) := by
      field_simp
    rwa [h'] at h
  linarith

theorem proteostasis_subcritical {K R Φ c m0 : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hc : 0 < c) (hΛ : Φ / R < c / (c + K)) (hstep : R / K ≤ 1)
    (hm00 : 0 ≤ m0) (hm0 : m0 ≤ c) :
    (∀ t, 0 ≤ protSeq K R Φ m0 t ∧ protSeq K R Φ m0 t ≤ c) ∧
      (∀ t, max 0 (protSeq K R Φ m0 t - c) ^ 2 = 0) := by
  have hbound : ∀ t, 0 ≤ protSeq K R Φ m0 t ∧ protSeq K R Φ m0 t ≤ c := by
    intro t
    induction t with
    | zero => exact ⟨hm00, hm0⟩
    | succ t ih =>
        refine ⟨?_, ?_⟩
        · unfold protSeq
          exact le_max_left _ _
        · unfold protSeq
          exact protStep_le hK hR hc hΛ hstep ih.1 ih.2
  refine ⟨hbound, fun t => ?_⟩
  have hm := (hbound t).2
  have : protSeq K R Φ m0 t - c ≤ 0 := by linarith
  rw [max_eq_left this]
  ring

def K_CLOG_OLIG : ℝ := 0.42

noncomputable def thetaClog (K O : ℝ) : ℝ := O / (O + K)

theorem thetaClog_bounds {K O : ℝ} (hK : 0 < K) (hO : 0 ≤ O) :
    0 ≤ thetaClog K O ∧ thetaClog K O < 1 := by
  unfold thetaClog
  constructor
  · positivity
  · rw [div_lt_one (by linarith)]
    linarith

theorem thetaClog_strictMono {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (thetaClog K) (Set.Ici 0) := by
  intro O1 hO1 O2 hO2 h12
  have hO1' : 0 ≤ O1 := hO1
  have hO2' : 0 ≤ O2 := hO2
  unfold thetaClog
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

noncomputable def Rprot (k f C K O : ℝ) : ℝ := k * f * (1 - thetaClog K O) * C

theorem Rprot_strictAnti {k f C K : ℝ} (hk : 0 < k) (hf : 0 < f) (hC : 0 < C)
    (hK : 0 < K) : StrictAntiOn (Rprot k f C K) (Set.Ici 0) := by
  intro O1 hO1 O2 hO2 h12
  have hθ : thetaClog K O1 < thetaClog K O2 := thetaClog_strictMono hK hO1 hO2 h12
  unfold Rprot
  have hcoef : 0 < k * f * C := by positivity
  nlinarith

structure ProteostasisParams where
  phi : ℝ
  cChap : ℝ
  cProt : ℝ
  kClog : ℝ

noncomputable def reducedMap (p : ProteostasisParams) (x : ℝ) : ℝ :=
  if x ≤ p.kClog then p.cChap * x else 1 - p.cProt * (1 - x)

noncomputable def bistableWitness : ProteostasisParams :=
  { phi := 1 / 4, cChap := 1 / 2, cProt := 1 / 2, kClog := 1 / 2 }

theorem bistableWitness_map (x : ℝ) :
    reducedMap bistableWitness x = if x ≤ 1 / 2 then x / 2 else (x + 1) / 2 := by
  unfold reducedMap bistableWitness
  by_cases h : x ≤ 1 / 2
  · rw [ite_eq_left h, ite_eq_left h]; ring
  · rw [ite_eq_right h, ite_eq_right h]; ring

def iterMap (f : ℝ → ℝ) : Nat → ℝ → ℝ
  | 0, x => x
  | t + 1, x => iterMap f t (f x)

noncomputable def witnessMap : ℝ → ℝ := fun x =>
  if x ≤ 1 / 2 then x / 2 else (x + 1) / 2

theorem witnessMap_eq (x : ℝ) : witnessMap x = reducedMap bistableWitness x := by
  rw [bistableWitness_map]
  rfl

theorem witnessMap_zero : witnessMap 0 = 0 := by
  unfold witnessMap; norm_num

theorem witnessMap_one : witnessMap 1 = 1 := by
  unfold witnessMap; norm_num

theorem iterMap_low (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    ∀ t, iterMap witnessMap t x = x / (2 : ℝ) ^ t := by
  intro t
  have aux : ∀ t (x : ℝ), 0 ≤ x → x ≤ 1 / 2 →
      iterMap witnessMap t x = x / (2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
        intro x _ _; simp [iterMap]
    | succ t ih =>
        intro x h0 h1
        rw [iterMap]
        have hx' : witnessMap x = x / 2 := by
          unfold witnessMap; rw [ite_eq_left h1]
        rw [hx', ih (x / 2) (by positivity) (by nlinarith)]
        field_simp
        ring
  exact aux t x hx0 hx

theorem iterMap_high (x : ℝ) (hx : 1 / 2 < x) (hx1 : x ≤ 1) :
    ∀ t, iterMap witnessMap t x = 1 - (1 - x) / (2 : ℝ) ^ t := by
  intro t
  have aux : ∀ t (x : ℝ), 1 / 2 < x → x ≤ 1 →
      iterMap witnessMap t x = 1 - (1 - x) / (2 : ℝ) ^ t := by
    intro t
    induction t with
    | zero =>
        intro x _ _; simp [iterMap]
    | succ t ih =>
        intro x h0 h1
        rw [iterMap]
        have hxnot : ¬ x ≤ 1 / 2 := by linarith
        have hx' : witnessMap x = (x + 1) / 2 := by
          unfold witnessMap
          rw [ite_eq_right hxnot]
        rw [hx', ih ((x + 1) / 2) (by linarith) (by linarith)]
        field_simp
        ring
  exact aux t x hx hx1

theorem bistable_hysteresis :
    (∀ t, iterMap witnessMap t (1 / 4) = (1 / 4) / (2 : ℝ) ^ t) ∧
      (∀ t, iterMap witnessMap t (3 / 4) = 1 - (1 / 4) / (2 : ℝ) ^ t) ∧
      (∀ t, iterMap witnessMap t (1 / 4) < iterMap witnessMap t (3 / 4)) := by
  constructor
  · intro t
    exact iterMap_low (1 / 4) (by norm_num) (by norm_num) t
  constructor
  · intro t
    have h := iterMap_high (3 / 4) (by norm_num) (by norm_num) t
    convert h using 2; ring
  · intro t
    rw [iterMap_low (1 / 4) (by norm_num) (by norm_num) t,
      iterMap_high (3 / 4) (by norm_num) (by norm_num) t]
    have hpow : 1 ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have hpos : 0 < (2 : ℝ) ^ t := by positivity
    have : (1 / 4) / (2 : ℝ) ^ t ≤ 1 / 4 := by
      rw [div_le_iff₀ hpos]
      nlinarith
    nlinarith

noncomputable def distW (w : Fin 3 → ℝ) (x y : ℝ × ℝ × ℝ) : ℝ :=
  max (|x.1 - y.1| / w 0) (max (|x.2.1 - y.2.1| / w 1) (|x.2.2 - y.2.2| / w 2))

def orbit {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | t + 1 => orbit f (f x) t

theorem orbit_contracts {f : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)} {xstar : ℝ × ℝ × ℝ}
    {w : Fin 3 → ℝ} {q δ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hδ : 0 < δ)
    (hcontr : ∀ x, distW w x xstar ≤ δ →
      distW w (f x) xstar ≤ q * distW w x xstar) :
    ∀ t x, distW w x xstar ≤ δ →
      distW w (orbit f x t) xstar ≤ q ^ t * distW w x xstar := by
  intro t
  induction t with
  | zero =>
      intro x hx
      simp [orbit]
  | succ t ih =>
      intro x hx
      have hfxδ : distW w (f x) xstar ≤ δ := by
        have h1 : q * distW w x xstar ≤ q * δ := mul_le_mul_of_nonneg_left hx hq0
        have h2 : q * δ ≤ δ := by nlinarith
        linarith [hcontr x hx]
      calc distW w (orbit f x (t + 1)) xstar
          = distW w (orbit f (f x) t) xstar := rfl
        _ ≤ q ^ t * distW w (f x) xstar := ih (f x) hfxδ
        _ ≤ q ^ t * (q * distW w x xstar) :=
            mul_le_mul_of_nonneg_left (hcontr x hx) (pow_nonneg hq0 t)
        _ = q ^ (t + 1) * distW w x xstar := by
            rw [pow_succ]
            ring

theorem eigenvalue_norm_lt_one
    {n : Nat} [NeZero n] {J : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i)
    (hrow : ∀ i, (∑ j, |J i j| * w j) < w i)
    {lam : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : ∀ i, lam * v i = ∑ j, (J i j : ℂ) * v j) :
    ‖lam‖ < 1 := by
  let M : Fin n → ℝ := fun i => ‖v i‖ / w i
  have hv_exists : ∃ j, v j ≠ 0 := by
    by_contra h
    apply hv
    funext j
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hv_exists
  have hMj_pos : 0 < M j := by
    unfold M
    exact div_pos (norm_pos_iff.mpr hj) (hw j)
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) M ⟨j, Finset.mem_univ j⟩
  have hMi_pos : 0 < M i := lt_of_lt_of_le hMj_pos (hmax j (Finset.mem_univ j))
  have hvi_ne : v i ≠ 0 := by
    intro h
    have : M i = 0 := by simp [M, h]
    linarith
  have hvi_pos : 0 < ‖v i‖ := norm_pos_iff.mpr hvi_ne
  have hchain : ‖lam‖ * ‖v i‖ < ‖v i‖ := by
    have h1 : ‖lam‖ * ‖v i‖ = ‖∑ j, (J i j : ℂ) * v j‖ := by
      rw [← heig i, norm_mul]
    rw [h1]
    have h2 : ‖∑ j, (J i j : ℂ) * v j‖ ≤ ∑ j, ‖(J i j : ℂ) * v j‖ :=
      norm_sum_le _ _
    have h3 : (∑ j, ‖(J i j : ℂ) * v j‖) ≤ ∑ j, |J i j| * (M i * w j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      have hJ : ‖(J i j : ℂ)‖ = |J i j| := RCLike.norm_ofReal (J i j)
      rw [hJ]
      have hvj : ‖v j‖ = M j * w j := by
        unfold M
        exact (div_mul_cancel₀ _ (ne_of_gt (hw j))).symm
      rw [hvj]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hmax j (Finset.mem_univ j)) (le_of_lt (hw j)))
        (abs_nonneg _)
    have h4 : (∑ j, |J i j| * (M i * w j)) = M i * ∑ j, |J i j| * w j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h5 : M i * (∑ j, |J i j| * w j) < M i * w i :=
      mul_lt_mul_of_pos_left (hrow i) hMi_pos
    have h6 : M i * w i = ‖v i‖ := by
      unfold M
      exact div_mul_cancel₀ _ (ne_of_gt (hw i))
    calc ‖∑ j, (J i j : ℂ) * v j‖ ≤ ∑ j, ‖(J i j : ℂ) * v j‖ := h2
      _ ≤ ∑ j, |J i j| * (M i * w j) := h3
      _ = M i * ∑ j, |J i j| * w j := h4
      _ < M i * w i := h5
      _ = ‖v i‖ := h6
  have hchain' : ‖v i‖ * ‖lam‖ < ‖v i‖ * 1 := by
    simpa [mul_comm] using hchain
  exact lt_of_mul_lt_mul_left hchain' (norm_nonneg _)

structure KnowlesParams where
  KM : ℝ
  cCrit : ℝ
  kNucPrim : ℝ
  kNucSec : ℝ
  kElong : ℝ
  kDecay : ℝ
  kClog : ℝ
  rChap : ℝ
  rProt : ℝ
  kOlig : ℝ
  kDisagg : ℝ
  Phi : ℝ

noncomputable def knowlesR (p : KnowlesParams) (O : ℝ) : ℝ :=
  p.rChap + p.rProt * p.kClog / (O + p.kClog)

noncomputable def knowlesPrim (p : KnowlesParams) (m : ℝ) : ℝ :=
  p.kNucPrim * max 0 (m - p.cCrit) ^ 2

noncomputable def knowlesOligoProd (p : KnowlesParams) (m F : ℝ) : ℝ :=
  p.kOlig * ((85 / 100) * max 0 (m - p.cCrit) + (18 / 100) * m * F)

noncomputable def knowlesSec (p : KnowlesParams) (m F : ℝ) : ℝ :=
  p.kNucSec * m ^ 2 * F

noncomputable def knowlesElong (p : KnowlesParams) (m F : ℝ) : ℝ :=
  p.kElong * m * F

noncomputable def knowlesDisagg (p : KnowlesParams) (F : ℝ) : ℝ :=
  p.kDisagg * F

noncomputable def knowlesMap (p : KnowlesParams) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ( x.1 + p.Phi - knowlesR p x.2.1 * x.1 / (x.1 + p.KM)
      - (1 / 2) * knowlesPrim p x.1 - (3 / 10) * knowlesElong p x.1 x.2.2,
    x.2.1 + knowlesOligoProd p x.1 x.2.2 - p.kDecay * x.2.1,
    x.2.2 + knowlesPrim p x.1 + knowlesSec p x.1 x.2.2
      + knowlesElong p x.1 x.2.2 - knowlesDisagg p x.2.2 )

noncomputable def knowlesParams : KnowlesParams :=
  { KM := 1 / 9, cCrit := 3 / 5, kNucPrim := 3 / 2, kNucSec := 1 / 100,
    kElong := 0, kDecay := 1, kClog := 1 / 28,
    rChap := 5386727 / 1646400, rProt := 315839 / 548800,
    kOlig := 700 / 467, kDisagg := 223 / 490, Phi := 15783 / 4900 }

noncomputable def knowlesHealthy : ℝ × ℝ × ℝ := (4 / 7, 0, 0)

noncomputable def knowlesClogged : ℝ × ℝ × ℝ := (8 / 7, 1, 1)

noncomputable def knowlesIndMax (p : KnowlesParams) (m : ℝ) : ℝ :=
  if p.cCrit < m then 1 else 0

noncomputable def knowlesJacobian (p : KnowlesParams) (x : ℝ × ℝ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let m := x.1
  let O := x.2.1
  let F := x.2.2
  let R := knowlesR p O
  let dR := p.rProt * p.kClog / (O + p.kClog) ^ 2
  let ip := knowlesIndMax p m
  !![ 1 - R * p.KM / (m + p.KM) ^ 2
        - p.kNucPrim * (m - p.cCrit) * ip - (3 / 10) * p.kElong * F,
      dR * m / (m + p.KM),
      -(3 / 10) * p.kElong * m;
     p.kOlig * ((85 / 100) * ip + (18 / 100) * F),
      1 - p.kDecay,
      p.kOlig * (18 / 100) * m;
     2 * p.kNucPrim * (m - p.cCrit) * ip + 2 * p.kNucSec * m * F + p.kElong * F,
      0,
      1 + p.kNucSec * m ^ 2 + p.kElong * m - p.kDisagg ]

noncomputable def knowlesWeightHealthy : Fin 3 → ℝ := ![1, 1 / 100, 1 / 60]

noncomputable def knowlesWeightClogged : Fin 3 → ℝ := ![1 / 14, 1, 5 / 8]

theorem knowlesHealthy_fixed : knowlesMap knowlesParams knowlesHealthy = knowlesHealthy := by
  ext <;> simp [knowlesMap, knowlesParams, knowlesHealthy, knowlesR, knowlesPrim,
    knowlesOligoProd, knowlesSec, knowlesElong, knowlesDisagg] <;> norm_num

theorem knowlesClogged_fixed : knowlesMap knowlesParams knowlesClogged = knowlesClogged := by
  ext <;> simp [knowlesMap, knowlesParams, knowlesClogged, knowlesR, knowlesPrim,
    knowlesOligoProd, knowlesSec, knowlesElong, knowlesDisagg] <;> norm_num

theorem knowles_fixed_points_distinct : knowlesHealthy ≠ knowlesClogged := by
  simp [knowlesHealthy, knowlesClogged]

theorem knowlesHealthy_rows :
    ∀ i, (∑ j, |knowlesJacobian knowlesParams knowlesHealthy i j|
      * knowlesWeightHealthy j) < knowlesWeightHealthy i := by
  intro i
  fin_cases i <;>
    simp [knowlesJacobian, knowlesParams, knowlesHealthy, knowlesWeightHealthy,
      knowlesR, knowlesIndMax, Fin.sum_univ_three] <;> norm_num

theorem knowlesClogged_rows :
    ∀ i, (∑ j, |knowlesJacobian knowlesParams knowlesClogged i j|
      * knowlesWeightClogged j) < knowlesWeightClogged i := by
  intro i
  fin_cases i <;>
    simp [knowlesJacobian, knowlesParams, knowlesClogged, knowlesWeightClogged,
      knowlesR, knowlesIndMax, Fin.sum_univ_three] <;> norm_num

theorem knowlesHealthy_spectral (lam : ℂ) (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (heig : ∀ i, lam * v i =
      ∑ j, (knowlesJacobian knowlesParams knowlesHealthy i j : ℂ) * v j) :
    ‖lam‖ < 1 :=
  eigenvalue_norm_lt_one (n := 3) (J := knowlesJacobian knowlesParams knowlesHealthy)
    (w := knowlesWeightHealthy)
    (by intro i; fin_cases i <;> norm_num [knowlesWeightHealthy])
    knowlesHealthy_rows hv heig

theorem knowlesClogged_spectral (lam : ℂ) (v : Fin 3 → ℂ) (hv : v ≠ 0)
    (heig : ∀ i, lam * v i =
      ∑ j, (knowlesJacobian knowlesParams knowlesClogged i j : ℂ) * v j) :
    ‖lam‖ < 1 :=
  eigenvalue_norm_lt_one (n := 3) (J := knowlesJacobian knowlesParams knowlesClogged)
    (w := knowlesWeightClogged)
    (by intro i; fin_cases i <;> norm_num [knowlesWeightClogged])
    knowlesClogged_rows hv heig

theorem knowles_full_two_stable_fixed_points :
    knowlesMap knowlesParams knowlesHealthy = knowlesHealthy ∧
      knowlesMap knowlesParams knowlesClogged = knowlesClogged ∧
      knowlesHealthy ≠ knowlesClogged ∧
      (∀ i, (∑ j, |knowlesJacobian knowlesParams knowlesHealthy i j|
        * knowlesWeightHealthy j) < knowlesWeightHealthy i) ∧
      (∀ i, (∑ j, |knowlesJacobian knowlesParams knowlesClogged i j|
        * knowlesWeightClogged j) < knowlesWeightClogged i) ∧
      (∀ (lam : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
        (∀ i, lam * v i =
          ∑ j, (knowlesJacobian knowlesParams knowlesHealthy i j : ℂ) * v j) →
        ‖lam‖ < 1) ∧
      (∀ (lam : ℂ) (v : Fin 3 → ℂ), v ≠ 0 →
        (∀ i, lam * v i =
          ∑ j, (knowlesJacobian knowlesParams knowlesClogged i j : ℂ) * v j) →
        ‖lam‖ < 1) :=
  ⟨knowlesHealthy_fixed, knowlesClogged_fixed, knowles_fixed_points_distinct,
    knowlesHealthy_rows, knowlesClogged_rows, knowlesHealthy_spectral,
    knowlesClogged_spectral⟩

noncomputable def misfoldFlux (B k : ℝ) : ℝ :=
  k * 0.14 * (0.55 + 0.45 * k ^ (1.35 : ℝ)) * B

theorem misfoldFlux_strictMono {B : ℝ} (hB : 0 < B) :
    StrictMonoOn (misfoldFlux B) (Set.Ioi 0) := by
  intro k1 hk1 k2 hk2 h12
  have hk1' : 0 ≤ k1 := le_of_lt hk1
  have hrpow : k1 ^ (1.35 : ℝ) < k2 ^ (1.35 : ℝ) :=
    Real.rpow_lt_rpow hk1' h12 (by norm_num)
  have hfac : 0.55 + 0.45 * k1 ^ (1.35 : ℝ) < 0.55 + 0.45 * k2 ^ (1.35 : ℝ) := by
    nlinarith
  have hfac1 : 0 < 0.55 + 0.45 * k1 ^ (1.35 : ℝ) := by positivity
  have hk2' : 0 ≤ k2 := le_of_lt hk2
  have hk2pow : 0 ≤ k2 ^ (1.35 : ℝ) := Real.rpow_nonneg hk2' _
  have hfac2 : 0 ≤ 0.55 + 0.45 * k2 ^ (1.35 : ℝ) := by nlinarith
  have hk1k2 : k1 * (0.55 + 0.45 * k1 ^ (1.35 : ℝ))
      < k2 * (0.55 + 0.45 * k2 ^ (1.35 : ℝ)) :=
    mul_lt_mul h12 hfac.le hfac1 hk2'
  have hmul := mul_lt_mul_of_pos_left hk1k2
    (mul_pos (by norm_num : (0 : ℝ) < 0.14) hB)
  unfold misfoldFlux
  calc k1 * 0.14 * (0.55 + 0.45 * k1 ^ (1.35 : ℝ)) * B
      = 0.14 * B * (k1 * (0.55 + 0.45 * k1 ^ (1.35 : ℝ))) := by ring
    _ < 0.14 * B * (k2 * (0.55 + 0.45 * k2 ^ (1.35 : ℝ))) := hmul
    _ = k2 * 0.14 * (0.55 + 0.45 * k2 ^ (1.35 : ℝ)) * B := by ring

theorem misfoldFlux_avg_strictMono {B : ℝ} (hB : 0 < B) :
    StrictMonoOn (fun k => misfoldFlux B k / k) (Set.Ioi 0) := by
  intro k1 hk1 k2 hk2 h12
  have hrpow : k1 ^ (1.35 : ℝ) < k2 ^ (1.35 : ℝ) :=
    Real.rpow_lt_rpow (le_of_lt hk1) h12 (by norm_num)
  have hfac : 0.55 + 0.45 * k1 ^ (1.35 : ℝ) < 0.55 + 0.45 * k2 ^ (1.35 : ℝ) := by
    nlinarith
  have h1 : misfoldFlux B k1 / k1 = 0.14 * B * (0.55 + 0.45 * k1 ^ (1.35 : ℝ)) := by
    unfold misfoldFlux
    field_simp [ne_of_gt (show 0 < k1 from hk1)]
  have h2 : misfoldFlux B k2 / k2 = 0.14 * B * (0.55 + 0.45 * k2 ^ (1.35 : ℝ)) := by
    unfold misfoldFlux
    field_simp [ne_of_gt (show 0 < k2 from hk2)]
  change misfoldFlux B k1 / k1 < misfoldFlux B k2 / k2
  rw [h1, h2]
  nlinarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 0.14) hB) (sub_pos.mpr hfac)]

theorem lambda_strictMono {B R : ℝ} (hB : 0 < B) (hR : 0 < R) :
    StrictMonoOn (fun k => misfoldFlux B k / R) (Set.Ioi 0) := by
  intro k1 hk1 k2 hk2 h12
  have h := misfoldFlux_strictMono hB hk1 hk2 h12
  exact div_lt_div_of_pos_right h hR

theorem viable_domain_downward {B R T k1 k2 : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hk1 : 0 < k1) (h12 : k1 ≤ k2)
    (h : misfoldFlux B k2 / R < T) : misfoldFlux B k1 / R < T := by
  have hk2 : 0 < k2 := lt_of_lt_of_le hk1 h12
  have hle : misfoldFlux B k1 ≤ misfoldFlux B k2 := by
    rcases lt_or_eq_of_le h12 with hlt | heq
    · exact le_of_lt (misfoldFlux_strictMono hB hk1 hk2 hlt)
    · rw [heq]
  have hdiv : misfoldFlux B k1 / R ≤ misfoldFlux B k2 / R :=
    div_le_div_of_nonneg_right hle (le_of_lt hR)
  linarith

lemma abs_div_le_of_nonneg {a b L : ℝ} (hb : 0 < b) (h : |a| ≤ L * b) :
    |a / b| ≤ L := by
  rw [abs_div, abs_of_pos hb, div_le_iff₀ hb]
  exact h

noncomputable def knowlesM (x : ℝ × ℝ × ℝ) : ℝ := (knowlesMap knowlesParams x).1
noncomputable def knowlesO (x : ℝ × ℝ × ℝ) : ℝ := (knowlesMap knowlesParams x).2.1
noncomputable def knowlesF (x : ℝ × ℝ × ℝ) : ℝ := (knowlesMap knowlesParams x).2.2

private theorem knowles_R_diff (xO yO : ℝ) (hxOK : xO + 1 / 28 ≠ 0) (hyOK : yO + 1 / 28 ≠ 0) :
    knowlesR knowlesParams xO - knowlesR knowlesParams yO =
      -(315839 / 548800) * (1 / 28) * (xO - yO) / ((xO + 1 / 28) * (yO + 1 / 28)) := by
  have h1 : knowlesR knowlesParams xO - knowlesR knowlesParams yO =
      (315839 / 548800) * ((1 / 28) / (xO + 1 / 28) - (1 / 28) / (yO + 1 / 28)) := by
    unfold knowlesR knowlesParams
    ring
  rw [h1, div_sub_div _ _ hxOK hyOK]
  ring

private theorem knowles_bracket_diff (xm ym xO yO : ℝ)
    (hxK : xm + 1 / 9 ≠ 0) (hyK : ym + 1 / 9 ≠ 0) :
    knowlesR knowlesParams xO * xm / (xm + 1 / 9) -
      knowlesR knowlesParams yO * ym / (ym + 1 / 9) =
    (xm - ym) * (knowlesR knowlesParams xO * (1 / 9) / ((xm + 1 / 9) * (ym + 1 / 9))) +
      (knowlesR knowlesParams xO - knowlesR knowlesParams yO) * ym / (ym + 1 / 9) := by
  apply mul_right_cancel₀ (mul_ne_zero hxK hyK)
  rw [sub_mul, add_mul ((xm - ym) * _)]
  have h1 : knowlesR knowlesParams xO * xm / (xm + 1 / 9) * ((xm + 1 / 9) * (ym + 1 / 9)) =
      knowlesR knowlesParams xO * xm * (ym + 1 / 9) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hxK]
  have h2 : knowlesR knowlesParams yO * ym / (ym + 1 / 9) * ((xm + 1 / 9) * (ym + 1 / 9)) =
      knowlesR knowlesParams yO * ym * (xm + 1 / 9) := by
    rw [mul_comm (xm + 1 / 9), ← mul_assoc, div_mul_cancel₀ _ hyK]
  have h3 : (xm - ym) * (knowlesR knowlesParams xO * (1 / 9) / ((xm + 1 / 9) * (ym + 1 / 9))) *
      ((xm + 1 / 9) * (ym + 1 / 9)) =
      (xm - ym) * (knowlesR knowlesParams xO * (1 / 9)) := by
    rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hxK hyK)]
  have h4 : (knowlesR knowlesParams xO - knowlesR knowlesParams yO) * ym / (ym + 1 / 9) *
      ((xm + 1 / 9) * (ym + 1 / 9)) =
      (knowlesR knowlesParams xO - knowlesR knowlesParams yO) * ym * (xm + 1 / 9) := by
    rw [mul_comm (xm + 1 / 9), ← mul_assoc, div_mul_cancel₀ _ hyK]
  rw [h1, h2, h3, h4]
  ring

private theorem knowlesHealthy_R_bounds {xO : ℝ} (hlo : -(1 / 1000 : ℝ) ≤ xO)
    (hhi : xO ≤ 1 / 1000) :
    (383 / 100 : ℝ) ≤ knowlesR knowlesParams xO ∧ knowlesR knowlesParams xO ≤ 4 := by
  have hEq : knowlesR knowlesParams xO =
      5386727 / 1646400 + ((315839 / 548800) * (1 / 28)) / (xO + 1 / 28) := by
    unfold knowlesR knowlesParams
    ring
  have hpos : (0 : ℝ) < xO + 1 / 28 := by linarith
  constructor
  · have hmain : (383 / 100 - 5386727 / 1646400 : ℝ) ≤
        ((315839 / 548800) * (1 / 28)) / (xO + 1 / 28) := by
      rw [le_div_iff₀ hpos]
      linarith
    linarith
  · have hmain : ((315839 / 548800) * (1 / 28)) / (xO + 1 / 28) ≤
        (4 - 5386727 / 1646400 : ℝ) := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith

private theorem knowlesHealthy_A_bound {xm ym xO : ℝ}
    (hRlo : (383 / 100 : ℝ) ≤ knowlesR knowlesParams xO)
    (hRhi : knowlesR knowlesParams xO ≤ 4)
    (hxm : |xm - 4 / 7| ≤ 1 / 1000) (hym : |ym - 4 / 7| ≤ 1 / 1000) :
    |1 - knowlesR knowlesParams xO * (1 / 9) / ((xm + 1 / 9) * (ym + 1 / 9))| ≤ 1 / 10 := by
  have hxmb := abs_le.mp hxm
  have hymb := abs_le.mp hym
  have hdenlo : (46 / 100 : ℝ) ≤ (xm + 1 / 9) * (ym + 1 / 9) := by nlinarith only [hxmb.1, hymb.1]
  have hdenhi : (xm + 1 / 9) * (ym + 1 / 9) ≤ (47 / 100 : ℝ) := by
    nlinarith only [hxmb.1, hxmb.2, hymb.1, hymb.2]
  have hdenpos : (0 : ℝ) < (xm + 1 / 9) * (ym + 1 / 9) := by linarith
  rw [abs_le]
  constructor
  · rw [neg_le]
    have h1 : knowlesR knowlesParams xO * (1 / 9) ≤ 11 / 10 * ((xm + 1 / 9) * (ym + 1 / 9)) := by
      nlinarith only [hRhi, hdenlo]
    rw [← div_le_iff₀ hdenpos] at h1
    linarith
  · have h1 : 9 / 10 * ((xm + 1 / 9) * (ym + 1 / 9)) ≤ knowlesR knowlesParams xO * (1 / 9) := by
      nlinarith only [hRlo, hdenhi]
    rw [← le_div_iff₀ hdenpos] at h1
    linarith

private theorem knowlesHealthy_B_bound {ym xO yO : ℝ}
    (hym : |ym - 4 / 7| ≤ 1 / 1000) (hxO : |xO| ≤ 1 / 1000) (hyO : |yO| ≤ 1 / 1000) :
    |(315839 / 548800) * (1 / 28) * ym / ((xO + 1 / 28) * (yO + 1 / 28) * (ym + 1 / 9))| ≤ 20 := by
  have hymb := abs_le.mp hym
  have hxOb := abs_le.mp hxO
  have hyOb := abs_le.mp hyO
  have h1 : (243 / 7000 : ℝ) ≤ xO + 1 / 28 := by linarith [hxOb.1]
  have h2 : (243 / 7000 : ℝ) ≤ yO + 1 / 28 := by linarith [hyOb.1]
  have h3 : (68 / 100 : ℝ) ≤ ym + 1 / 9 := by linarith [hymb.1]
  have hden : 0 < (xO + 1 / 28) * (yO + 1 / 28) * (ym + 1 / 9) := by
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  apply abs_div_le_of_nonneg hden
  rw [abs_of_pos (by linarith [hymb.1] : (0 : ℝ) < (315839 / 548800) * (1 / 28) * ym)]
  have hp : (243 / 7000 : ℝ) * (243 / 7000) * (68 / 100) ≤
      (xO + 1 / 28) * (yO + 1 / 28) * (ym + 1 / 9) :=
    mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by linarith)) h3 (by norm_num)
      (mul_nonneg (by linarith) (by linarith))
  nlinarith only [hp, hymb.2]

theorem knowlesHealthy_m_lip {x y : ℝ × ℝ × ℝ}
    (hxm : |x.1 - 4 / 7| ≤ 1 / 1000) (hxO : |x.2.1| ≤ 1 / 1000)
    (hym : |y.1 - 4 / 7| ≤ 1 / 1000) (hyO : |y.2.1| ≤ 1 / 1000) :
    |knowlesM x - knowlesM y| ≤ (1 / 10) * |x.1 - y.1| + 20 * |x.2.1 - y.2.1| := by
  have hxmb := abs_le.mp hxm
  have hymb := abs_le.mp hym
  have hxOb := abs_le.mp hxO
  have hyOb := abs_le.mp hyO
  have hxK : x.1 + 1 / 9 ≠ 0 := by linarith
  have hyK : y.1 + 1 / 9 ≠ 0 := by linarith
  have hxOK : x.2.1 + 1 / 28 ≠ 0 := by linarith
  have hyOK : y.2.1 + 1 / 28 ≠ 0 := by linarith
  have hxmax : max 0 (x.1 - 3 / 5) = 0 := by rw [max_eq_left]; linarith
  have hymax : max 0 (y.1 - 3 / 5) = 0 := by rw [max_eq_left]; linarith
  have hfac : knowlesM x - knowlesM y =
      (x.1 - y.1) -
        (knowlesR knowlesParams x.2.1 * x.1 / (x.1 + 1 / 9) -
          knowlesR knowlesParams y.2.1 * y.1 / (y.1 + 1 / 9)) := by
    unfold knowlesM knowlesMap knowlesPrim knowlesElong
    simp only [knowlesParams, hxmax, hymax]
    ring
  have hbr := knowles_bracket_diff x.1 y.1 x.2.1 y.2.1 hxK hyK
  have hR := knowles_R_diff x.2.1 y.2.1 hxOK hyOK
  have hm : knowlesM x - knowlesM y =
      (x.1 - y.1) *
        (1 - knowlesR knowlesParams x.2.1 * (1 / 9) / ((x.1 + 1 / 9) * (y.1 + 1 / 9))) +
      (x.2.1 - y.2.1) *
        ((315839 / 548800) * (1 / 28) * y.1 /
          ((x.2.1 + 1 / 28) * (y.2.1 + 1 / 28) * (y.1 + 1 / 9))) := by
    rw [hfac, hbr, hR]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  obtain ⟨hRlo, hRhi⟩ := knowlesHealthy_R_bounds hxOb.1 hxOb.2
  have hA := knowlesHealthy_A_bound hRlo hRhi hxm hym
  have hB := knowlesHealthy_B_bound hym hxO hyO
  calc |knowlesM x - knowlesM y|
      = |(x.1 - y.1) *
          (1 - knowlesR knowlesParams x.2.1 * (1 / 9) / ((x.1 + 1 / 9) * (y.1 + 1 / 9))) +
        (x.2.1 - y.2.1) *
          ((315839 / 548800) * (1 / 28) * y.1 /
            ((x.2.1 + 1 / 28) * (y.2.1 + 1 / 28) * (y.1 + 1 / 9)))| := by rw [hm]
    _ ≤ |(x.1 - y.1) *
          (1 - knowlesR knowlesParams x.2.1 * (1 / 9) / ((x.1 + 1 / 9) * (y.1 + 1 / 9)))| +
        |(x.2.1 - y.2.1) *
          ((315839 / 548800) * (1 / 28) * y.1 /
            ((x.2.1 + 1 / 28) * (y.2.1 + 1 / 28) * (y.1 + 1 / 9)))| := abs_add_le _ _
    _ = |x.1 - y.1| * |1 - knowlesR knowlesParams x.2.1 * (1 / 9) / ((x.1 + 1 / 9) * (y.1 + 1 / 9))| +
        |x.2.1 - y.2.1| * |(315839 / 548800) * (1 / 28) * y.1 /
          ((x.2.1 + 1 / 28) * (y.2.1 + 1 / 28) * (y.1 + 1 / 9))| := by
      rw [abs_mul, abs_mul]
    _ ≤ |x.1 - y.1| * (1 / 10) + |x.2.1 - y.2.1| * 20 := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    _ = (1 / 10) * |x.1 - y.1| + 20 * |x.2.1 - y.2.1| := by ring

private theorem knowlesClogged_R_bounds {xO : ℝ} (hlo : 1 - 1 / 1000 ≤ xO) (_hhi : xO ≤ 1 + 1 / 1000) :
    (3 : ℝ) ≤ knowlesR knowlesParams xO ∧ knowlesR knowlesParams xO ≤ 33 / 10 := by
  have hEq : knowlesR knowlesParams xO =
      5386727 / 1646400 + ((315839 / 548800) * (1 / 28)) / (xO + 1 / 28) := by
    unfold knowlesR knowlesParams
    ring
  have hpos : (0 : ℝ) < xO + 1 / 28 := by linarith
  constructor
  · have hmain : (3 - 5386727 / 1646400 : ℝ) ≤
        ((315839 / 548800) * (1 / 28)) / (xO + 1 / 28) := by
      rw [le_div_iff₀ hpos]
      linarith
    linarith
  · have hmain : ((315839 / 548800) * (1 / 28)) / (xO + 1 / 28) ≤
        (33 / 10 - 5386727 / 1646400 : ℝ) := by
      rw [div_le_iff₀ hpos]
      linarith
    linarith

private theorem knowlesClogged_A_bound {xm ym xO : ℝ}
    (hxm : |xm - 8 / 7| ≤ 1 / 1000) (hym : |ym - 8 / 7| ≤ 1 / 1000)
    (hxO : |xO - 1| ≤ 1 / 1000) :
    |1 - knowlesR knowlesParams xO * (1 / 9) / ((xm + 1 / 9) * (ym + 1 / 9))
      - (1 / 2) * (3 / 2) * (xm + ym - 2 * (3 / 5))| ≤ 1 / 4 := by
  have hxmb := abs_le.mp hxm
  have hymb := abs_le.mp hym
  have hxOb := abs_le.mp hxO
  obtain ⟨hR3, hR33⟩ := knowlesClogged_R_bounds (xO := xO) (by linarith [hxOb.1]) (by linarith [hxOb.2])
  have hdenlo : (156 / 100 : ℝ) ≤ (xm + 1 / 9) * (ym + 1 / 9) := by
    nlinarith only [hxmb.1, hymb.1]
  have hdenhi : (xm + 1 / 9) * (ym + 1 / 9) ≤ (158 / 100 : ℝ) := by
    nlinarith only [hxmb.1, hxmb.2, hymb.1, hymb.2]
  have hdenpos : (0 : ℝ) < (xm + 1 / 9) * (ym + 1 / 9) := by linarith
  have hXlo : (1 / 5 : ℝ) ≤ knowlesR knowlesParams xO * (1 / 9) / ((xm + 1 / 9) * (ym + 1 / 9)) := by
    rw [le_div_iff₀ hdenpos]
    nlinarith only [hR3, hdenhi]
  have hXhi : knowlesR knowlesParams xO * (1 / 9) / ((xm + 1 / 9) * (ym + 1 / 9)) ≤ (1 / 4 : ℝ) := by
    rw [div_le_iff₀ hdenpos]
    nlinarith only [hR33, hdenlo]
  have hZlo : (3 / 4 : ℝ) ≤ (1 / 2) * (3 / 2) * (xm + ym - 2 * (3 / 5)) := by nlinarith only [hxmb.1, hymb.1]
  have hZhi : (1 / 2) * (3 / 2) * (xm + ym - 2 * (3 / 5)) ≤ (7 / 8 : ℝ) := by nlinarith only [hxmb.2, hymb.2]
  rw [abs_le]
  constructor <;> linarith

private theorem knowlesClogged_B_bound {ym xO yO : ℝ}
    (hym : |ym - 8 / 7| ≤ 1 / 1000) (hxO : |xO - 1| ≤ 1 / 1000) (hyO : |yO - 1| ≤ 1 / 1000) :
    |(315839 / 548800) * (1 / 28) * ym / ((xO + 1 / 28) * (yO + 1 / 28) * (ym + 1 / 9))| ≤ 1 / 50 := by
  have hymb := abs_le.mp hym
  have hxOb := abs_le.mp hxO
  have hyOb := abs_le.mp hyO
  have h1 : (1 : ℝ) ≤ xO + 1 / 28 := by linarith [hxOb.1]
  have h2 : (1 : ℝ) ≤ yO + 1 / 28 := by linarith [hyOb.1]
  have h3 : (5 / 4 : ℝ) ≤ ym + 1 / 9 := by linarith [hymb.1]
  have hden : 0 < (xO + 1 / 28) * (yO + 1 / 28) * (ym + 1 / 9) := by
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  apply abs_div_le_of_nonneg hden
  rw [abs_of_pos (by linarith [hymb.1] : (0 : ℝ) < (315839 / 548800) * (1 / 28) * ym)]
  have hp : (1 : ℝ) * 1 * (5 / 4) ≤ (xO + 1 / 28) * (yO + 1 / 28) * (ym + 1 / 9) :=
    mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by linarith)) h3 (by norm_num)
      (mul_nonneg (by linarith) (by linarith))
  nlinarith only [hp, hymb.2]

theorem knowlesClogged_m_lip {x y : ℝ × ℝ × ℝ}
    (hxm : |x.1 - 8 / 7| ≤ 1 / 1000) (hxO : |x.2.1 - 1| ≤ 1 / 1000)
    (hym : |y.1 - 8 / 7| ≤ 1 / 1000) (hyO : |y.2.1 - 1| ≤ 1 / 1000) :
    |knowlesM x - knowlesM y| ≤ (1 / 4) * |x.1 - y.1| + (1 / 50) * |x.2.1 - y.2.1| := by
  have hxmb := abs_le.mp hxm
  have hymb := abs_le.mp hym
  have hxOb := abs_le.mp hxO
  have hyOb := abs_le.mp hyO
  have hxK : x.1 + 1 / 9 ≠ 0 := by linarith
  have hyK : y.1 + 1 / 9 ≠ 0 := by linarith
  have hxOK : x.2.1 + 1 / 28 ≠ 0 := by linarith
  have hyOK : y.2.1 + 1 / 28 ≠ 0 := by linarith
  have hxmax : max 0 (x.1 - 3 / 5) = x.1 - 3 / 5 := by rw [max_eq_right]; linarith
  have hymax : max 0 (y.1 - 3 / 5) = y.1 - 3 / 5 := by rw [max_eq_right]; linarith
  have hfac : knowlesM x - knowlesM y =
      (x.1 - y.1) -
        (knowlesR knowlesParams x.2.1 * x.1 / (x.1 + 1 / 9) -
          knowlesR knowlesParams y.2.1 * y.1 / (y.1 + 1 / 9)) -
        (1 / 2) * (3 / 2) * ((x.1 - 3 / 5) ^ 2 - (y.1 - 3 / 5) ^ 2) := by
    unfold knowlesM knowlesMap knowlesPrim knowlesElong
    simp only [knowlesParams, hxmax, hymax]
    ring
  have hbr := knowles_bracket_diff x.1 y.1 x.2.1 y.2.1 hxK hyK
  have hR := knowles_R_diff x.2.1 y.2.1 hxOK hyOK
  have hsq : (x.1 - 3 / 5) ^ 2 - (y.1 - 3 / 5) ^ 2 =
      (x.1 - y.1) * (x.1 + y.1 - 2 * (3 / 5)) := by ring
  have hm : knowlesM x - knowlesM y =
      (x.1 - y.1) *
        (1 - knowlesR knowlesParams x.2.1 * (1 / 9) / ((x.1 + 1 / 9) * (y.1 + 1 / 9))
          - (1 / 2) * (3 / 2) * (x.1 + y.1 - 2 * (3 / 5))) +
      (x.2.1 - y.2.1) *
        ((315839 / 548800) * (1 / 28) * y.1 /
          ((x.2.1 + 1 / 28) * (y.2.1 + 1 / 28) * (y.1 + 1 / 9))) := by
    rw [hfac, hbr, hR, hsq]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hA := knowlesClogged_A_bound hxm hym hxO
  have hB := knowlesClogged_B_bound hym hxO hyO
  calc |knowlesM x - knowlesM y|
      = |(x.1 - y.1) * (1 - knowlesR knowlesParams x.2.1 * (1 / 9) /
            ((x.1 + 1 / 9) * (y.1 + 1 / 9)) - (1 / 2) * (3 / 2) *
              (x.1 + y.1 - 2 * (3 / 5))) +
        (x.2.1 - y.2.1) * ((315839 / 548800) * (1 / 28) * y.1 /
          ((x.2.1 + 1 / 28) * (y.2.1 + 1 / 28) * (y.1 + 1 / 9)))| := by rw [hm]
    _ ≤ |(x.1 - y.1) * (1 - knowlesR knowlesParams x.2.1 * (1 / 9) /
            ((x.1 + 1 / 9) * (y.1 + 1 / 9)) - (1 / 2) * (3 / 2) *
              (x.1 + y.1 - 2 * (3 / 5)))| +
        |(x.2.1 - y.2.1) * ((315839 / 548800) * (1 / 28) * y.1 /
          ((x.2.1 + 1 / 28) * (y.2.1 + 1 / 28) * (y.1 + 1 / 9)))| := abs_add_le _ _
    _ = |x.1 - y.1| * |1 - knowlesR knowlesParams x.2.1 * (1 / 9) /
            ((x.1 + 1 / 9) * (y.1 + 1 / 9)) - (1 / 2) * (3 / 2) *
              (x.1 + y.1 - 2 * (3 / 5))| +
        |x.2.1 - y.2.1| * |(315839 / 548800) * (1 / 28) * y.1 /
          ((x.2.1 + 1 / 28) * (y.2.1 + 1 / 28) * (y.1 + 1 / 9))| := by
      rw [abs_mul, abs_mul]
    _ ≤ |x.1 - y.1| * (1 / 4) + |x.2.1 - y.2.1| * (1 / 50) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    _ = (1 / 4) * |x.1 - y.1| + (1 / 50) * |x.2.1 - y.2.1| := by ring

theorem knowlesClogged_oligo_lip {x y : ℝ × ℝ × ℝ}
    (hxm : |x.1 - 8 / 7| ≤ 1 / 1000) (hym : |y.1 - 8 / 7| ≤ 1 / 1000)
    (hxF : |x.2.2 - 1| ≤ 1 / 1000) (hyF : |y.2.2 - 1| ≤ 1 / 1000) :
    |knowlesO x - knowlesO y| ≤ (8 / 5) * |x.1 - y.1| + (1 / 3) * |x.2.2 - y.2.2| := by
  have hxmb := abs_le.mp hxm
  have hymb := abs_le.mp hym
  have hxFb := abs_le.mp hxF
  have hyFb := abs_le.mp hyF
  have hxmax : max 0 (x.1 - 3 / 5) = x.1 - 3 / 5 := by rw [max_eq_right]; linarith
  have hymax : max 0 (y.1 - 3 / 5) = y.1 - 3 / 5 := by rw [max_eq_right]; linarith
  have hfac : knowlesO x - knowlesO y =
      (700 / 467) *
        ((17 / 20) * ((x.1 - 3 / 5) - (y.1 - 3 / 5)) +
          (9 / 50) * ((x.1 - y.1) * x.2.2 + y.1 * (x.2.2 - y.2.2))) := by
    unfold knowlesO knowlesMap knowlesOligoProd knowlesParams
    simp only [hxmax, hymax]
    ring
  rw [hfac, abs_mul]
  have hk : |(700 / 467 : ℝ)| = 700 / 467 := abs_of_pos (by norm_num)
  rw [hk]
  have hinner : |(17 / 20) * ((x.1 - 3 / 5) - (y.1 - 3 / 5)) +
        (9 / 50) * ((x.1 - y.1) * x.2.2 + y.1 * (x.2.2 - y.2.2))| ≤
      (17 / 20) * |x.1 - y.1| +
        (9 / 50) * (|x.1 - y.1| * (1 + 1 / 1000) + (8 / 7 + 1 / 1000) * |x.2.2 - y.2.2|) := by
    have h1 : |(17 / 20) * ((x.1 - 3 / 5) - (y.1 - 3 / 5))| =
        (17 / 20) * |x.1 - y.1| := by
      rw [show (x.1 - 3 / 5) - (y.1 - 3 / 5) = x.1 - y.1 by ring, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 17 / 20)]
    have h2 : |(9 / 50) * ((x.1 - y.1) * x.2.2 + y.1 * (x.2.2 - y.2.2))| ≤
        (9 / 50) * (|x.1 - y.1| * (1 + 1 / 1000) + (8 / 7 + 1 / 1000) * |x.2.2 - y.2.2|) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9 / 50)]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul]
      apply add_le_add
      · have hxFabs : |x.2.2| ≤ 1 + 1 / 1000 := by
          rw [abs_of_pos (by linarith [hxFb.1])]
          linarith [hxFb.2]
        exact mul_le_mul_of_nonneg_left hxFabs (abs_nonneg _)
      · have hy1 : |y.1| ≤ 8 / 7 + 1 / 1000 := by
          rw [abs_of_pos (by linarith [hymb.1])]
          linarith [hymb.2]
        exact mul_le_mul_of_nonneg_right hy1 (abs_nonneg _)
    exact le_trans (abs_add_le _ _) (add_le_add h1.le h2)
  have hstep : (700 / 467) *
      ((17 / 20) * |x.1 - y.1| +
        (9 / 50) * (|x.1 - y.1| * (1 + 1 / 1000) + (8 / 7 + 1 / 1000) * |x.2.2 - y.2.2|)) ≤
      (8 / 5) * |x.1 - y.1| + (1 / 3) * |x.2.2 - y.2.2| := by
    have hc1 : (700 / 467 : ℝ) * ((17 / 20) + (9 / 50) * (1 + 1 / 1000)) ≤ 8 / 5 := by norm_num
    have hc2 : (700 / 467 : ℝ) * (9 / 50) * (8 / 7 + 1 / 1000) ≤ 1 / 3 := by norm_num
    have hA : ((700 / 467) * ((17 / 20) + (9 / 50) * (1 + 1 / 1000))) * |x.1 - y.1| ≤
        (8 / 5) * |x.1 - y.1| := mul_le_mul_of_nonneg_right hc1 (abs_nonneg (x.1 - y.1))
    have hB : ((700 / 467) * (9 / 50) * (8 / 7 + 1 / 1000)) * |x.2.2 - y.2.2| ≤
        (1 / 3) * |x.2.2 - y.2.2| := mul_le_mul_of_nonneg_right hc2 (abs_nonneg (x.2.2 - y.2.2))
    rw [show (700 / 467) * ((17 / 20) * |x.1 - y.1| +
        (9 / 50) * (|x.1 - y.1| * (1 + 1 / 1000) + (8 / 7 + 1 / 1000) * |x.2.2 - y.2.2|))
        = ((700 / 467) * ((17 / 20) + (9 / 50) * (1 + 1 / 1000))) * |x.1 - y.1| +
          ((700 / 467) * (9 / 50) * (8 / 7 + 1 / 1000)) * |x.2.2 - y.2.2| by ring]
    linarith
  exact le_trans (mul_le_mul_of_nonneg_left hinner (by norm_num)) hstep

theorem knowlesHealthy_oligo_lip {x y : ℝ × ℝ × ℝ}
    (hxm : |x.1 - 4 / 7| ≤ 1 / 1000) (hym : |y.1 - 4 / 7| ≤ 1 / 1000)
    (hxF : |x.2.2| ≤ 1 / 1000) (hyF : |y.2.2| ≤ 1 / 1000) :
    |knowlesO x - knowlesO y| ≤ (3 / 10000) * |x.1 - y.1| + (1 / 6) * |x.2.2 - y.2.2| := by
  have hxmb := abs_le.mp hxm
  have hymb := abs_le.mp hym
  have hxFb := abs_le.mp hxF
  have hyFb := abs_le.mp hyF
  have hxmax : max 0 (x.1 - 3 / 5) = 0 := by rw [max_eq_left]; linarith
  have hymax : max 0 (y.1 - 3 / 5) = 0 := by rw [max_eq_left]; linarith
  have hfac : knowlesO x - knowlesO y =
      (700 / 467) * (9 / 50) *
        ((x.1 - y.1) * x.2.2 + y.1 * (x.2.2 - y.2.2)) := by
    unfold knowlesO knowlesMap knowlesOligoProd knowlesParams
    simp only [hxmax, hymax, mul_zero]
    ring
  rw [hfac, abs_mul]
  have hk : |(700 / 467 : ℝ) * (9 / 50)| = (700 / 467 : ℝ) * (9 / 50) :=
    abs_of_pos (by norm_num)
  rw [hk]
  have hinner : |(x.1 - y.1) * x.2.2 + y.1 * (x.2.2 - y.2.2)| ≤
      |x.1 - y.1| * (1 / 1000) + (4 / 7 + 1 / 1000) * |x.2.2 - y.2.2| := by
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left hxF (abs_nonneg _)
    · have hy1 : |y.1| ≤ 4 / 7 + 1 / 1000 := by
        rw [abs_of_pos (by linarith [hymb.1])]
        linarith [hymb.2]
      exact mul_le_mul_of_nonneg_right hy1 (abs_nonneg _)
  have hstep : (700 / 467) * (9 / 50) *
      (|x.1 - y.1| * (1 / 1000) + (4 / 7 + 1 / 1000) * |x.2.2 - y.2.2|) ≤
      (3 / 10000) * |x.1 - y.1| + (1 / 6) * |x.2.2 - y.2.2| := by
    nlinarith [abs_nonneg (x.1 - y.1), abs_nonneg (x.2.2 - y.2.2)]
  exact le_trans (mul_le_mul_of_nonneg_left hinner (by positivity)) hstep

theorem knowlesHealthy_fibril_lip {x y : ℝ × ℝ × ℝ}
    (hxm : |x.1 - 4 / 7| ≤ 1 / 1000) (hym : |y.1 - 4 / 7| ≤ 1 / 1000)
    (hyF : |y.2.2| ≤ 1 / 1000) :
    |knowlesF x - knowlesF y| ≤ (3 / 5) * |x.2.2 - y.2.2| + (1 / 50000) * |x.1 - y.1| := by
  have hxmb := abs_le.mp hxm
  have hymb := abs_le.mp hym
  have hyFb := abs_le.mp hyF
  have hxmax : max 0 (x.1 - 3 / 5) = 0 := by rw [max_eq_left]; linarith
  have hymax : max 0 (y.1 - 3 / 5) = 0 := by rw [max_eq_left]; linarith
  have hfac : knowlesF x - knowlesF y =
      (x.2.2 - y.2.2) * (1 + (1 / 100) * x.1 ^ 2 - 223 / 490) +
        y.2.2 * (1 / 100) * (x.1 ^ 2 - y.1 ^ 2) := by
    unfold knowlesF knowlesMap knowlesPrim knowlesSec knowlesElong knowlesDisagg knowlesParams
    simp only [hxmax, hymax]
    ring
  rw [hfac]
  have hcoef : |1 + (1 / 100) * x.1 ^ 2 - 223 / 490| ≤ 3 / 5 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hmterm : |y.2.2 * (1 / 100) * (x.1 ^ 2 - y.1 ^ 2)| ≤ (1 / 50000) * |x.1 - y.1| := by
    rw [show x.1 ^ 2 - y.1 ^ 2 = (x.1 - y.1) * (x.1 + y.1) by ring]
    rw [show y.2.2 * (1 / 100) * ((x.1 - y.1) * (x.1 + y.1))
        = (y.2.2 * (1 / 100) * (x.1 + y.1)) * (x.1 - y.1) by ring]
    rw [abs_mul]
    have hcoef2 : |y.2.2 * (1 / 100) * (x.1 + y.1)| ≤ 1 / 50000 := by
      rw [abs_le]
      constructor <;> nlinarith
    exact mul_le_mul_of_nonneg_right hcoef2 (abs_nonneg _)
  calc |(x.2.2 - y.2.2) * (1 + (1 / 100) * x.1 ^ 2 - 223 / 490) +
        y.2.2 * (1 / 100) * (x.1 ^ 2 - y.1 ^ 2)|
      ≤ |(x.2.2 - y.2.2) * (1 + (1 / 100) * x.1 ^ 2 - 223 / 490)| +
        |y.2.2 * (1 / 100) * (x.1 ^ 2 - y.1 ^ 2)| := abs_add_le _ _
    _ = |x.2.2 - y.2.2| * |1 + (1 / 100) * x.1 ^ 2 - 223 / 490| +
        |y.2.2 * (1 / 100) * (x.1 ^ 2 - y.1 ^ 2)| := by rw [abs_mul]
    _ ≤ |x.2.2 - y.2.2| * (3 / 5) + (1 / 50000) * |x.1 - y.1| :=
        add_le_add (mul_le_mul_of_nonneg_left hcoef (abs_nonneg _)) hmterm
    _ = (3 / 5) * |x.2.2 - y.2.2| + (1 / 50000) * |x.1 - y.1| := by ring

theorem knowlesClogged_fibril_lip {x y : ℝ × ℝ × ℝ}
    (hxm : |x.1 - 8 / 7| ≤ 1 / 1000) (hym : |y.1 - 8 / 7| ≤ 1 / 1000)
    (hxF : |x.2.2 - 1| ≤ 1 / 1000) (hyF : |y.2.2 - 1| ≤ 1 / 1000) :
    |knowlesF x - knowlesF y| ≤ (5 / 2) * |x.1 - y.1| + (3 / 5) * |x.2.2 - y.2.2| := by
  have hxmb := abs_le.mp hxm
  have hymb := abs_le.mp hym
  have hxFb := abs_le.mp hxF
  have hyFb := abs_le.mp hyF
  have hxmax : max 0 (x.1 - 3 / 5) = x.1 - 3 / 5 := by rw [max_eq_right]; linarith
  have hymax : max 0 (y.1 - 3 / 5) = y.1 - 3 / 5 := by rw [max_eq_right]; linarith
  have hfac : knowlesF x - knowlesF y =
      (x.2.2 - y.2.2) * (1 - 223 / 490) +
      (x.1 - y.1) * ((3 / 2) * (x.1 + y.1 - 2 * (3 / 5))) +
      (x.1 - y.1) * ((1 / 100) * (x.1 + y.1) * x.2.2) +
      (x.2.2 - y.2.2) * ((1 / 100) * y.1 ^ 2) := by
    unfold knowlesF knowlesMap knowlesPrim knowlesSec knowlesElong knowlesDisagg knowlesParams
    simp only [hxmax, hymax]
    ring
  have hyFabs : |y.2.2| ≤ 1 + 1 / 1000 := by
    rw [abs_of_pos (by linarith [hyFb.1])]
    linarith [hyFb.2]
  have hcoefF : |1 - 223 / 490| + |(1 / 100) * y.1 ^ 2| ≤ 3 / 5 := by
    have hy2 : (0:ℝ) < (1 / 100) * y.1 ^ 2 :=
      mul_pos (by norm_num) (sq_pos_of_pos (by linarith [hymb.1]))
    rw [abs_of_pos hy2]
    nlinarith [hymb.1, hymb.2]
  have hcoefM : |(3 / 2) * (x.1 + y.1 - 2 * (3 / 5))| +
      |(1 / 100) * (x.1 + y.1) * x.2.2| ≤ 5 / 2 := by
    have hF : |x.2.2| ≤ 1 + 1 / 1000 := by
      rw [abs_of_pos (by linarith [hxFb.1])]
      linarith [hxFb.2]
    have h1 : |(3 / 2) * (x.1 + y.1 - 2 * (3 / 5))| ≤ (37 / 20 : ℝ) := by
      rw [abs_le]
      constructor <;> nlinarith
    have h2 : |(1 / 100) * (x.1 + y.1) * x.2.2| ≤ (3 / 100 : ℝ) := by
      have hprod : (0:ℝ) < (1 / 100) * (x.1 + y.1) * x.2.2 :=
        mul_pos (mul_pos (by norm_num) (by linarith [hxmb.1, hymb.1]))
          (by linarith [hxFb.1])
      rw [abs_of_pos hprod]
      nlinarith
    linarith
  have ht1 : |(x.2.2 - y.2.2) * (1 - 223 / 490)|
      = |x.2.2 - y.2.2| * |1 - 223 / 490| := by rw [abs_mul]
  have ht2 : |(x.1 - y.1) * ((3 / 2) * (x.1 + y.1 - 2 * (3 / 5)))|
      = |x.1 - y.1| * |(3 / 2) * (x.1 + y.1 - 2 * (3 / 5))| := by rw [abs_mul]
  have ht3 : |(x.1 - y.1) * ((1 / 100) * (x.1 + y.1) * x.2.2)|
      = |x.1 - y.1| * |(1 / 100) * (x.1 + y.1) * x.2.2| := by rw [abs_mul]
  have ht4 : |(x.2.2 - y.2.2) * ((1 / 100) * y.1 ^ 2)|
      = |x.2.2 - y.2.2| * |(1 / 100) * y.1 ^ 2| := by rw [abs_mul]
  calc |knowlesF x - knowlesF y|
      = |(x.2.2 - y.2.2) * (1 - 223 / 490) +
          (x.1 - y.1) * ((3 / 2) * (x.1 + y.1 - 2 * (3 / 5))) +
          (x.1 - y.1) * ((1 / 100) * (x.1 + y.1) * x.2.2) +
          (x.2.2 - y.2.2) * ((1 / 100) * y.1 ^ 2)| := by rw [hfac]
    _ ≤ |(x.2.2 - y.2.2) * (1 - 223 / 490)| +
          |(x.1 - y.1) * ((3 / 2) * (x.1 + y.1 - 2 * (3 / 5)))| +
          |(x.1 - y.1) * ((1 / 100) * (x.1 + y.1) * x.2.2)| +
          |(x.2.2 - y.2.2) * ((1 / 100) * y.1 ^ 2)| := by
        have h4 := abs_add_le
          ((x.2.2 - y.2.2) * (1 - 223 / 490) +
            (x.1 - y.1) * ((3 / 2) * (x.1 + y.1 - 2 * (3 / 5))) +
            (x.1 - y.1) * ((1 / 100) * (x.1 + y.1) * x.2.2))
          ((x.2.2 - y.2.2) * ((1 / 100) * y.1 ^ 2))
        have h3 := abs_add_le
          ((x.2.2 - y.2.2) * (1 - 223 / 490) +
            (x.1 - y.1) * ((3 / 2) * (x.1 + y.1 - 2 * (3 / 5))))
          ((x.1 - y.1) * ((1 / 100) * (x.1 + y.1) * x.2.2))
        have h2 := abs_add_le
          ((x.2.2 - y.2.2) * (1 - 223 / 490))
          ((x.1 - y.1) * ((3 / 2) * (x.1 + y.1 - 2 * (3 / 5))))
        linarith
    _ = |x.2.2 - y.2.2| * |1 - 223 / 490| +
          |x.1 - y.1| * |(3 / 2) * (x.1 + y.1 - 2 * (3 / 5))| +
          |x.1 - y.1| * |(1 / 100) * (x.1 + y.1) * x.2.2| +
          |x.2.2 - y.2.2| * |(1 / 100) * y.1 ^ 2| := by rw [ht1, ht2, ht3, ht4]
    _ = |x.1 - y.1| * (|(3 / 2) * (x.1 + y.1 - 2 * (3 / 5))| +
          |(1 / 100) * (x.1 + y.1) * x.2.2|) +
        |x.2.2 - y.2.2| * (|1 - 223 / 490| +
          |(1 / 100) * y.1 ^ 2|) := by ring
    _ ≤ |x.1 - y.1| * (5 / 2) + |x.2.2 - y.2.2| * (3 / 5) := by
        nlinarith [abs_nonneg (x.1 - y.1), abs_nonneg (x.2.2 - y.2.2)]
    _ = (5 / 2) * |x.1 - y.1| + (3 / 5) * |x.2.2 - y.2.2| := by ring

noncomputable def cwA : Fin 3 → ℝ := ![1, 1 / 1000, 1 / 1000]
noncomputable def cwB : Fin 3 → ℝ := ![1 / 20, 3 / 5, 1]

theorem distW_coord0 {w : Fin 3 → ℝ} {x y : ℝ × ℝ × ℝ} (hw : 0 < w 0) :
    |x.1 - y.1| ≤ w 0 * distW w x y := by
  have h : |x.1 - y.1| / w 0 ≤ distW w x y := le_max_left _ _
  rw [div_le_iff₀ hw] at h
  linarith

theorem distW_coord1 {w : Fin 3 → ℝ} {x y : ℝ × ℝ × ℝ} (hw : 0 < w 1) :
    |x.2.1 - y.2.1| ≤ w 1 * distW w x y := by
  have h : |x.2.1 - y.2.1| / w 1 ≤ distW w x y :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  rw [div_le_iff₀ hw] at h
  linarith

theorem distW_coord2 {w : Fin 3 → ℝ} {x y : ℝ × ℝ × ℝ} (hw : 0 < w 2) :
    |x.2.2 - y.2.2| ≤ w 2 * distW w x y := by
  have h : |x.2.2 - y.2.2| / w 2 ≤ distW w x y :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  rw [div_le_iff₀ hw] at h
  linarith

theorem distW_nonneg {w : Fin 3 → ℝ} {x y : ℝ × ℝ × ℝ}
    (hw0 : 0 < w 0) (_hw1 : 0 < w 1) (_hw2 : 0 < w 2) : 0 ≤ distW w x y := by
  unfold distW
  exact le_trans (div_nonneg (abs_nonneg _) (le_of_lt hw0)) (le_max_left _ _)

theorem box_coords {w : Fin 3 → ℝ} {xstar x : ℝ × ℝ × ℝ} {δ : ℝ}
    (hw0 : 0 < w 0) (hw1 : 0 < w 1) (hw2 : 0 < w 2)
    (h : distW w x xstar ≤ δ) :
    |x.1 - xstar.1| ≤ w 0 * δ ∧ |x.2.1 - xstar.2.1| ≤ w 1 * δ ∧
      |x.2.2 - xstar.2.2| ≤ w 2 * δ := by
  constructor
  · have hc := distW_coord0 (w := w) (x := x) (y := xstar) hw0
    have := mul_le_mul_of_nonneg_left h (le_of_lt hw0)
    linarith
  constructor
  · have hc := distW_coord1 (w := w) (x := x) (y := xstar) hw1
    have := mul_le_mul_of_nonneg_left h (le_of_lt hw1)
    linarith
  · have hc := distW_coord2 (w := w) (x := x) (y := xstar) hw2
    have := mul_le_mul_of_nonneg_left h (le_of_lt hw2)
    linarith

theorem knowlesHealthy_contraction :
    ∀ x y : ℝ × ℝ × ℝ,
      distW cwA x knowlesHealthy ≤ 1 / 1000 →
      distW cwA y knowlesHealthy ≤ 1 / 1000 →
      distW cwA (knowlesMap knowlesParams x) (knowlesMap knowlesParams y) ≤
        (2 / 3) * distW cwA x y := by
  intro x y hx hy
  have hd0 : 0 ≤ distW cwA x y :=
    distW_nonneg (by norm_num [cwA]) (by norm_num [cwA]) (by norm_num [cwA])
  have cx := box_coords (w := cwA) (xstar := knowlesHealthy) (x := x)
    (by norm_num [cwA]) (by norm_num [cwA]) (by norm_num [cwA]) hx
  have cy := box_coords (w := cwA) (xstar := knowlesHealthy) (x := y)
    (by norm_num [cwA]) (by norm_num [cwA]) (by norm_num [cwA]) hy
  have hxm : |x.1 - 4 / 7| ≤ 1 / 1000 := by
    have := cx.1; norm_num [cwA, knowlesHealthy] at this; exact this
  have hxO : |x.2.1| ≤ 1 / 1000 := by
    have := cx.2.1; norm_num [cwA, knowlesHealthy] at this; nlinarith
  have hxF : |x.2.2| ≤ 1 / 1000 := by
    have := cx.2.2; norm_num [cwA, knowlesHealthy] at this; nlinarith
  have hym : |y.1 - 4 / 7| ≤ 1 / 1000 := by
    have := cy.1; norm_num [cwA, knowlesHealthy] at this; exact this
  have hyO : |y.2.1| ≤ 1 / 1000 := by
    have := cy.2.1; norm_num [cwA, knowlesHealthy] at this; nlinarith
  have hyF : |y.2.2| ≤ 1 / 1000 := by
    have := cy.2.2; norm_num [cwA, knowlesHealthy] at this; nlinarith
  have hM := knowlesHealthy_m_lip hxm hxO hym hyO
  have hO := knowlesHealthy_oligo_lip hxm hym hxF hyF
  have hF := knowlesHealthy_fibril_lip hxm hym hyF
  have dm : |x.1 - y.1| ≤ distW cwA x y := by
    have := distW_coord0 (w := cwA) (x := x) (y := y) (by norm_num [cwA])
    simpa [cwA] using this
  have dO : |x.2.1 - y.2.1| ≤ (1 / 1000) * distW cwA x y := by
    have := distW_coord1 (w := cwA) (x := x) (y := y) (by norm_num [cwA])
    simpa [cwA] using this
  have dF : |x.2.2 - y.2.2| ≤ (1 / 1000) * distW cwA x y := by
    have := distW_coord2 (w := cwA) (x := x) (y := y) (by norm_num [cwA])
    simpa [cwA] using this
  have hMb : |knowlesM x - knowlesM y| ≤ (2 / 3) * distW cwA x y := by
    linarith [hM, dm, dO, hd0]
  have hOb : |knowlesO x - knowlesO y| ≤ (2 / 3) * distW cwA x y * (1 / 1000) := by
    have h1 : (1 / 6) * |x.2.2 - y.2.2| ≤ (1 / 6) * ((1 / 1000) * distW cwA x y) :=
      mul_le_mul_of_nonneg_left dF (by norm_num)
    have h2 : (3 / 10000) * |x.1 - y.1| ≤ (3 / 10000) * distW cwA x y :=
      mul_le_mul_of_nonneg_left dm (by norm_num)
    linarith [hO, h1, h2, hd0]
  have hFb : |knowlesF x - knowlesF y| ≤ (2 / 3) * distW cwA x y * (1 / 1000) := by
    have h1 : (3 / 5) * |x.2.2 - y.2.2| ≤ (3 / 5) * ((1 / 1000) * distW cwA x y) :=
      mul_le_mul_of_nonneg_left dF (by norm_num)
    have h2 : (1 / 50000) * |x.1 - y.1| ≤ (1 / 50000) * distW cwA x y :=
      mul_le_mul_of_nonneg_left dm (by norm_num)
    linarith [hF, h1, h2, hd0]
  change max (|knowlesM x - knowlesM y| / cwA 0)
      (max (|knowlesO x - knowlesO y| / cwA 1) (|knowlesF x - knowlesF y| / cwA 2)) ≤
    (2 / 3) * distW cwA x y
  rw [show cwA 0 = 1 by norm_num [cwA],
    show cwA 1 = 1 / 1000 by norm_num [cwA],
    show cwA 2 = 1 / 1000 by norm_num [cwA]]
  apply max_le
  · simpa [knowlesM] using hMb
  · apply max_le
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1 / 1000)]
      simpa [knowlesO] using hOb
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1 / 1000)]
      simpa [knowlesF] using hFb

theorem knowlesClogged_contraction :
    ∀ x y : ℝ × ℝ × ℝ,
      distW cwB x knowlesClogged ≤ 1 / 1000 →
      distW cwB y knowlesClogged ≤ 1 / 1000 →
      distW cwB (knowlesMap knowlesParams x) (knowlesMap knowlesParams y) ≤
        (3 / 4) * distW cwB x y := by
  intro x y hx hy
  have hd0 : 0 ≤ distW cwB x y :=
    distW_nonneg (by norm_num [cwB]) (by norm_num [cwB]) (by norm_num [cwB])
  have cx := box_coords (w := cwB) (xstar := knowlesClogged) (x := x)
    (by norm_num [cwB]) (by norm_num [cwB]) (by norm_num [cwB]) hx
  have cy := box_coords (w := cwB) (xstar := knowlesClogged) (x := y)
    (by norm_num [cwB]) (by norm_num [cwB]) (by norm_num [cwB]) hy
  have hxm : |x.1 - 8 / 7| ≤ 1 / 1000 := by
    have := cx.1; norm_num [cwB, knowlesClogged] at this; linarith
  have hxO : |x.2.1 - 1| ≤ 1 / 1000 := by
    have := cx.2.1; norm_num [cwB, knowlesClogged] at this; linarith
  have hxF : |x.2.2 - 1| ≤ 1 / 1000 := by
    have := cx.2.2; norm_num [cwB, knowlesClogged] at this; linarith
  have hym : |y.1 - 8 / 7| ≤ 1 / 1000 := by
    have := cy.1; norm_num [cwB, knowlesClogged] at this; linarith
  have hyO : |y.2.1 - 1| ≤ 1 / 1000 := by
    have := cy.2.1; norm_num [cwB, knowlesClogged] at this; linarith
  have hyF : |y.2.2 - 1| ≤ 1 / 1000 := by
    have := cy.2.2; norm_num [cwB, knowlesClogged] at this; linarith
  have hM := knowlesClogged_m_lip hxm hxO hym hyO
  have hO := knowlesClogged_oligo_lip hxm hym hxF hyF
  have hF := knowlesClogged_fibril_lip hxm hym hxF hyF
  have dm : |x.1 - y.1| ≤ (1 / 20) * distW cwB x y := by
    have := distW_coord0 (w := cwB) (x := x) (y := y) (by norm_num [cwB])
    simpa [cwB] using this
  have dO : |x.2.1 - y.2.1| ≤ (3 / 5) * distW cwB x y := by
    have := distW_coord1 (w := cwB) (x := x) (y := y) (by norm_num [cwB])
    simpa [cwB] using this
  have dF : |x.2.2 - y.2.2| ≤ 1 * distW cwB x y := by
    have := distW_coord2 (w := cwB) (x := x) (y := y) (by norm_num [cwB])
    simpa [cwB] using this
  have hMb : |knowlesM x - knowlesM y| ≤ (3 / 4) * distW cwB x y * (1 / 20) := by
    have h1 : (1 / 4) * |x.1 - y.1| ≤ (1 / 4) * ((1 / 20) * distW cwB x y) :=
      mul_le_mul_of_nonneg_left dm (by norm_num)
    have h2 : (1 / 50) * |x.2.1 - y.2.1| ≤ (1 / 50) * ((3 / 5) * distW cwB x y) :=
      mul_le_mul_of_nonneg_left dO (by norm_num)
    linarith [hM, h1, h2, hd0]
  have hOb : |knowlesO x - knowlesO y| ≤ (3 / 4) * distW cwB x y * (3 / 5) := by
    have h1 : (8 / 5) * |x.1 - y.1| ≤ (8 / 5) * ((1 / 20) * distW cwB x y) :=
      mul_le_mul_of_nonneg_left dm (by norm_num)
    have h2 : (1 / 3) * |x.2.2 - y.2.2| ≤ (1 / 3) * (1 * distW cwB x y) :=
      mul_le_mul_of_nonneg_left dF (by norm_num)
    linarith [hO, h1, h2, hd0]
  have hFb : |knowlesF x - knowlesF y| ≤ (3 / 4) * distW cwB x y := by
    have h1 : (5 / 2) * |x.1 - y.1| ≤ (5 / 2) * ((1 / 20) * distW cwB x y) :=
      mul_le_mul_of_nonneg_left dm (by norm_num)
    have h2 : (3 / 5) * |x.2.2 - y.2.2| ≤ (3 / 5) * (1 * distW cwB x y) :=
      mul_le_mul_of_nonneg_left dF (by norm_num)
    linarith [hF, h1, h2, hd0]
  change max (|knowlesM x - knowlesM y| / cwB 0)
      (max (|knowlesO x - knowlesO y| / cwB 1) (|knowlesF x - knowlesF y| / cwB 2)) ≤
    (3 / 4) * distW cwB x y
  rw [show cwB 0 = 1 / 20 by norm_num [cwB],
    show cwB 1 = 3 / 5 by norm_num [cwB],
    show cwB 2 = 1 by norm_num [cwB]]
  apply max_le
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1 / 20)]
    simpa [knowlesM] using hMb
  · apply max_le
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3 / 5)]
      simpa [knowlesO] using hOb
    · simpa [knowlesF] using hFb

theorem distW_self (w : Fin 3 → ℝ) (x : ℝ × ℝ × ℝ) : distW w x x = 0 := by
  simp [distW]

theorem knowlesHealthy_basin (x : ℝ × ℝ × ℝ)
    (hx : distW cwA x knowlesHealthy ≤ 1 / 1000) :
    ∀ t, distW cwA (orbit (knowlesMap knowlesParams) x t) knowlesHealthy ≤
      (2 / 3) ^ t * distW cwA x knowlesHealthy := by
  intro t
  exact orbit_contracts (f := knowlesMap knowlesParams) (xstar := knowlesHealthy)
    (w := cwA) (q := 2 / 3) (δ := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun z hz => by
      have h := knowlesHealthy_contraction z knowlesHealthy hz (by
        rw [distW_self]
        norm_num)
      simpa [knowlesHealthy_fixed] using h) t x hx

theorem knowlesClogged_basin (x : ℝ × ℝ × ℝ)
    (hx : distW cwB x knowlesClogged ≤ 1 / 1000) :
    ∀ t, distW cwB (orbit (knowlesMap knowlesParams) x t) knowlesClogged ≤
      (3 / 4) ^ t * distW cwB x knowlesClogged := by
  intro t
  exact orbit_contracts (f := knowlesMap knowlesParams) (xstar := knowlesClogged)
    (w := cwB) (q := 3 / 4) (δ := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num)
    (fun z hz => by
      have h := knowlesClogged_contraction z knowlesClogged hz (by
        rw [distW_self]
        norm_num)
      simpa [knowlesClogged_fixed] using h) t x hx

noncomputable def initHealthy : ℝ × ℝ × ℝ := (4 / 7 + 1 / 2000, 1 / 1000000, 0)
noncomputable def initClogged : ℝ × ℝ × ℝ := (8 / 7 + 1 / 40000, 1, 1 + 1 / 2000)

theorem knowles_path_dependent_hysteresis :
    knowlesHealthy ≠ knowlesClogged ∧ initHealthy ≠ initClogged ∧
      (∀ t, distW cwA (orbit (knowlesMap knowlesParams) initHealthy t) knowlesHealthy ≤
        (2 / 3) ^ t * distW cwA initHealthy knowlesHealthy) ∧
      (∀ t, distW cwB (orbit (knowlesMap knowlesParams) initClogged t) knowlesClogged ≤
        (3 / 4) ^ t * distW cwB initClogged knowlesClogged) := by
  refine ⟨knowles_fixed_points_distinct, ?_, ?_, ?_⟩
  · norm_num [initHealthy, initClogged]
  · exact knowlesHealthy_basin initHealthy (by norm_num [distW, cwA, knowlesHealthy, initHealthy])
  · exact knowlesClogged_basin initClogged (by norm_num [distW, cwB, knowlesClogged, initClogged])

end FiberFold
