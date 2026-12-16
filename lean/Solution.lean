import FiberFold

namespace FiberFoldChallenge

structure NestedBiologicalCA (V S Theta : Type) where
  E : V → V → Prop
  symmetric : ∀ a b, E a b → E b a
  thetaDNA : Theta
  localRule : Theta → (V → S) → V → S
  locality : ∀ θ (s s' : V → S) (v : V),
    (∀ u, u = v ∨ E u v → s u = s' u) → localRule θ s v = localRule θ s' v
  project : V → V
  backproject : V → V

def NestedBiologicalCA.step (A : NestedBiologicalCA V S Theta)
    (s : V → S) : V → S :=
  fun v => A.localRule A.thetaDNA s v

def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterate f n x)

def NestedBiologicalCA.stepN (A : NestedBiologicalCA V S Theta)
    (k : Nat) (s : V → S) : V → S :=
  iterate A.step k s

inductive Path {V : Type} (E : V → V → Prop) : Nat → V → V → Prop
  | nil (a : V) : Path E 0 a a
  | cons {n : Nat} {a b c : V} : Path E n a b → E b c → Path E (n + 1) a c

def Ball {V : Type} (E : V → V → Prop) (w : V) (k : Nat) (u : V) : Prop :=
  ∃ n, n ≤ k ∧ Path E n w u

def Reachable {V : Type} (E : V → V → Prop) (a b : V) : Prop :=
  ∃ n, Path E n a b

structure TimeCA (V S : Type) where
  E : Nat → V → V → Prop
  rule : Nat → (V → S) → V → S
  locality : ∀ t (s s' : V → S) (v : V),
    (∀ u, u = v ∨ E t u v → s u = s' u) → rule t s v = rule t s' v

inductive Causal {V : Type} (E : Nat → V → V → Prop) : Nat → Nat → V → V → Prop
  | refl (t : Nat) (v : V) : Causal E t 0 v v
  | step {t k : Nat} {a b c : V} : Causal E t k a b →
      (b = c ∨ E (t + k) b c) → Causal E t (k + 1) a c

def TimeCA.run {V S : Type} (A : TimeCA V S) (t0 : Nat) :
    Nat → (V → S) → V → S
  | 0, s => s
  | k + 1, s => fun v => A.rule (t0 + k) (A.run t0 k s) v

private def toLibCA {V S Theta : Type} (A : NestedBiologicalCA V S Theta) :
    FiberFold.NestedBiologicalCA V S Theta :=
  { E := A.E, symmetric := A.symmetric, thetaDNA := A.thetaDNA,
    localRule := A.localRule, locality := A.locality,
    project := A.project, backproject := A.backproject }

private theorem stepN_comm {V S Theta : Type} (A : NestedBiologicalCA V S Theta)
    (k : Nat) (s : V → S) :
    A.stepN k s = (toLibCA A).stepN k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show A.step (A.stepN k s) = (toLibCA A).step ((toLibCA A).stepN k s)
      rw [ih]
      rfl

private theorem path_of_lib {V : Type} {E : V → V → Prop} {n : Nat} {a b : V}
    (hp : FiberFold.Path E n a b) : Path E n a b := by
  induction hp with
  | nil x => exact Path.nil x
  | cons _ he ih => exact Path.cons ih he

private theorem causal_to_lib {V : Type} {E : Nat → V → V → Prop} {t0 n : Nat} {a b : V}
    (hc : Causal E t0 n a b) : FiberFold.Causal E t0 n a b := by
  induction hc with
  | refl v => exact FiberFold.Causal.refl t0 v
  | step _ hst ih => exact FiberFold.Causal.step ih hst

private def toLibTimeCA {V S : Type} (A : TimeCA V S) : FiberFold.TimeCA V S :=
  { E := A.E, rule := A.rule, locality := A.locality }

private theorem timeRun_comm {V S : Type} (A : TimeCA V S) (t0 k : Nat) (s : V → S) :
    A.run t0 k s = (toLibTimeCA A).run t0 k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
      show (fun v => A.rule (t0 + k) (A.run t0 k s) v) =
        (fun v => (toLibTimeCA A).rule (t0 + k) ((toLibTimeCA A).run t0 k s) v)
      rw [ih]
      rfl

theorem ff_lightCone {V S Theta : Type} (A : NestedBiologicalCA V S Theta) :
    ∀ (k : Nat) (s s' : V → S) (w : V),
      (∀ u, Ball A.E w k u → s u = s' u) →
      A.stepN k s w = A.stepN k s' w := by
  intro k s s' w h
  rw [stepN_comm, stepN_comm]
  exact FiberFold.lightCone (toLibCA A) k s s' w fun u ⟨n, hn, hp⟩ =>
    h u ⟨n, hn, path_of_lib hp⟩

private theorem causal_of_lib {V : Type} {E : Nat → V → V → Prop} {t0 n : Nat} {a b : V}
    (hc : FiberFold.Causal E t0 n a b) : Causal E t0 n a b := by
  induction hc with
  | refl x => exact Causal.refl t0 x
  | step _ hst ih => exact Causal.step ih hst

theorem ff_firewall_blocking {V S : Type} (A : TimeCA V S)
    (k t0 : Nat) (Av Bv : V → Prop) (s s' : V → S)
    (hagree : ∀ u, ¬ Av u → s u = s' u)
    (hdisconnect : ∀ n u v, n ≤ k → Av u → Bv v → Causal A.E t0 n u v → False) :
    ∀ v, Bv v → A.run t0 k s v = A.run t0 k s' v := by
  intro v hBv
  rw [timeRun_comm, timeRun_comm]
  refine FiberFold.firewall_blocking (toLibTimeCA A) k t0 Av Bv s s' hagree ?_ v hBv
  intro n a b hn ha hb hc
  exact hdisconnect n a b hn ha hb (causal_of_lib hc)

theorem ff_patch_transplant {V S : Type} {E' : V → V → Prop}
    {Phi : (V → S) → V → S}
    (hloc : ∀ (s s' : V → S) (v : V),
      (∀ u, u = v ∨ E' u v → s u = s' u) → Phi s v = Phi s' v)
    {H boundary : V → Prop} {s s' : V → S}
    (hatt : ∀ v, H v → Phi s v = s v)
    (hclosed : ∀ v, H v → ∀ u, u = v ∨ E' u v → H u ∨ boundary u)
    (hagree : ∀ u, H u ∨ boundary u → s' u = s u) :
    ∀ v, H v → Phi s' v = s v :=
  FiberFold.patch_transplant hloc hatt hclosed hagree

theorem ff_percolation_cutoff {V S Theta : Type}
    (A : NestedBiologicalCA V S Theta) {u v : V}
    (hsep : ¬ Reachable A.E v u) (k : Nat) (s s' : V → S)
    (hagree : ∀ w, w ≠ u → s w = s' w) :
    A.stepN k s v = A.stepN k s' v := by
  rw [stepN_comm, stepN_comm]
  refine FiberFold.percolation_cutoff (toLibCA A) ?_ k s s' hagree
  intro ⟨n, hp⟩
  exact hsep ⟨n, path_of_lib hp⟩

def TOTAL_QNEURONS : Nat := 50000

structure Slice where
  name : String
  base : Nat
  count : Nat
deriving DecidableEq, Repr

def Slice.stop (s : Slice) : Nat := s.base + s.count

def hydration : Slice := { name := "HYDRATION", base := 0, count := 42000 }
def mito : Slice := { name := "MITO", base := 42000, count := 2000 }
def ribo : Slice := { name := "RIBO", base := 44000, count := 1000 }
def prot : Slice := { name := "PROT", base := 45000, count := 1000 }
def protein : Slice := { name := "PROTEIN", base := 46000, count := 2500 }
def chaperone : Slice := { name := "CHAPERONE", base := 48500, count := 1500 }

def slices : List Slice := [hydration, mito, ribo, prot, protein, chaperone]

def tanh64Lut (i : Nat) : Int := min 127 (Int.ofNat ((128 * i) / (i + 64)))

def intTanh64Fast (x : Int) : Int :=
  let ax := x.natAbs
  let y := if ax < 512 then tanh64Lut ax else 127
  if x < 0 then -y else y

def rule110 (l c r : Bool) : Bool := (c ^^ r) || (!l && c && r)

def rule110Step32 (s : BitVec 32) : BitVec 32 :=
  (s ^^^ s.rotateLeft 1) ||| (~~~(s.rotateRight 1) &&& s &&& s.rotateLeft 1)

def leftBit (s : BitVec 32) (k : Fin 32) : Bool := (s.rotateRight 1)[k]
def rightBit (s : BitVec 32) (k : Fin 32) : Bool := (s.rotateLeft 1)[k]

theorem ff_slice_counts_sum : (slices.map Slice.count).sum = TOTAL_QNEURONS := by
  exact FiberFold.slice_counts_sum

theorem ff_slices_cover (i : Nat) (h : i < TOTAL_QNEURONS) :
    ∃ s ∈ slices, s.base ≤ i ∧ i < s.stop := by
  have hi : i < FiberFold.TOTAL_QNEURONS := h
  unfold TOTAL_QNEURONS at h
  by_cases h1 : i < 42000
  · exact ⟨hydration, by simp [slices], Nat.zero_le _, h1⟩
  · by_cases h2 : i < 44000
    · exact ⟨mito, by simp [slices], Nat.le_of_not_lt h1, h2⟩
    · by_cases h3 : i < 45000
      · exact ⟨ribo, by simp [slices], Nat.le_of_not_lt h2, h3⟩
      · by_cases h4 : i < 46000
        · exact ⟨prot, by simp [slices], Nat.le_of_not_lt h3, h4⟩
        · by_cases h5 : i < 48500
          · exact ⟨protein, by simp [slices], Nat.le_of_not_lt h4, h5⟩
          · exact ⟨chaperone, by simp [slices], Nat.le_of_not_lt h5, h⟩

theorem ff_intTanh64Fast_bounds (x : Int) :
    -127 ≤ intTanh64Fast x ∧ intTanh64Fast x ≤ 127 :=
  FiberFold.intTanh64Fast_bounds x

theorem ff_rule110Step32_eq (s : BitVec 32) (k : Fin 32) :
    (rule110Step32 s)[k] = rule110 (leftBit s k) (s[k]) (rightBit s k) :=
  FiberFold.rule110Step32_eq s k

structure FBConfig where
  size : Nat
  fibers : Nat
  input_count : Nat
  output_count : Nat
  mix_steps : Nat
  base : Nat
deriving DecidableEq, Repr

def foldRange (n : Nat) (f : Nat → α → α) (init : α) : α :=
  (List.range n).foldl (fun acc j => f j acc) init

def setAt (f : Nat → Int) (i : Nat) (v : Int) : Nat → Int :=
  fun j => if j = i then v else f j

def clampInt (v lo hi : Int) : Int :=
  if v < lo then lo else if hi < v then hi else v

def dot (fibers : Nat) (W : Nat → Int) (S : Nat → Nat) (cur : Nat → Int)
    (j : Nat) : Int :=
  foldRange fibers
    (fun k acc => acc + W (j * fibers + k) * cur (S (j * fibers + k))) 0

def hiddenBias (B : Nat → Int) (F0 : Nat → Int) (j : Nat) : Int :=
  (B j <<< 3) + (F0 j <<< 1)

def firstField (fibers : Nat) (W : Nat → Int) (S : Nat → Nat)
    (B : Nat → Int) (F0 : Nat → Int) (cur : Nat → Int) (j : Nat) : Int :=
  ((dot fibers W S cur j) >>> 6) + hiddenBias B F0 j

def hiddenPass (fibers n j0 : Nat) (W : Nat → Int) (S : Nat → Nat)
    (B : Nat → Int) (F0 : Nat → Int) (cur : Nat → Int) : Nat → Int :=
  foldRange n
    (fun t cur =>
      let j := j0 + t
      setAt cur j (intTanh64Fast (firstField fibers W S B F0 cur j)))
    cur

def mixField (fibers : Nat) (W : Nat → Int) (S : Nat → Nat)
    (anchor hiddenBias : Nat → Int) (cur : Nat → Int) (j : Nat) : Int :=
  ((anchor j * 3) + ((dot fibers W S cur j) >>> 6) + hiddenBias j) >>> 2

def mixPass (fibers n j0 : Nat) (W : Nat → Int) (S : Nat → Nat)
    (anchor hiddenBias : Nat → Int) (cur : Nat → Int) : Nat → Int :=
  foldRange n
    (fun t cur =>
      let j := j0 + t
      setAt cur j (intTanh64Fast (mixField fibers W S anchor hiddenBias cur j)))
    cur

def mixLoop : Nat → ((Nat → Int) → Nat → Int) → (Nat → Int) → Nat → Int
  | 0, _, st => st
  | n + 1, f, st => mixLoop n f (f st)

def outAcc (input_count first_out output_count : Nat) (P : Nat → Int)
    (cur : Nat → Int) (o : Nat) : Int :=
  foldRange (first_out - input_count)
    (fun t acc =>
      let h := input_count + t
      if (h - input_count) % output_count = o then acc + ((P h * cur h) >>> 13) else acc)
    0

def finalField (cfg : FBConfig) (W : Nat → Int) (S : Nat → Nat)
    (P : Nat → Int) (B : Nat → Int) (cur : Nat → Int) (o : Nat) : Int :=
  let j := cfg.size - cfg.output_count + o
  ((dot cfg.fibers W S cur j) >>> 6)
    + outAcc cfg.input_count (cfg.size - cfg.output_count) cfg.output_count P cur o
    + (P j >>> 7) + (B j <<< 2)

def evalPureInt (cfg : FBConfig) (W : Nat → Int) (S : Nat → Nat)
    (P : Nat → Int) (B : Nat → Int) (F0 : Nat → Int)
    (inQ7 : Nat → Int) : Nat → Int :=
  let firstOut := cfg.size - cfg.output_count
  let cur0 : Nat → Int :=
    fun j => if j < cfg.input_count then clampInt (inQ7 j) (-127) 127 else 0
  let cur1 := hiddenPass cfg.fibers (firstOut - cfg.input_count) cfg.input_count
    W S B F0 cur0
  let anchor : Nat → Int := fun j => firstField cfg.fibers W S B F0 cur0 j
  let hb : Nat → Int := fun j => hiddenBias B F0 j
  let cur2 := mixLoop cfg.mix_steps
    (mixPass cfg.fibers (firstOut - cfg.input_count) cfg.input_count W S anchor hb) cur1
  fun o => if o < cfg.output_count then
    intTanh64Fast ((finalField cfg W S P B cur2 o) >>> 1)
  else 0

def PROTECTED_BASE : Nat := 46000
def PROTECTED_COUNT : Nat := 320
def PROTECTED_STOP : Nat := PROTECTED_BASE + PROTECTED_COUNT

def stepNeuronInPlace (words : Nat → Int) (off : Nat) (w0 w1 : Int) : Nat → Int :=
  setAt (setAt words off w0) (off + 1) w1

def stepWaveIndex (words : Nat → Int) (idx : Nat) : Nat → Int :=
  if idx < PROTECTED_BASE ∨ PROTECTED_STOP ≤ idx then
    stepNeuronInPlace words (2 * idx) (words (2 * idx) + 1) (words (2 * idx + 1) + 1)
  else words

def stepWaveWords (idxs : List Nat) (words : Nat → Int) : Nat → Int :=
  idxs.foldl stepWaveIndex words

theorem ff_evalPureInt_deterministic {cfg₁ cfg₂ : FBConfig}
    {W₁ W₂ : Nat → Int} {S₁ S₂ : Nat → Nat} {P₁ P₂ : Nat → Int}
    {B₁ B₂ : Nat → Int} {F₁ F₂ : Nat → Int} {I₁ I₂ : Nat → Int}
    (hc : cfg₁ = cfg₂) (hW : W₁ = W₂) (hS : S₁ = S₂) (hP : P₁ = P₂)
    (hB : B₁ = B₂) (hF : F₁ = F₂) (hI : I₁ = I₂) :
    evalPureInt cfg₁ W₁ S₁ P₁ B₁ F₁ I₁ = evalPureInt cfg₂ W₂ S₂ P₂ B₂ F₂ I₂ := by
  subst hc hW hS hP hB hF hI
  rfl

theorem ff_evalPureInt_out_q7_bounds (cfg : FBConfig) (W : Nat → Int) (S : Nat → Nat)
    (P : Nat → Int) (B : Nat → Int) (F0 : Nat → Int) (inQ7 : Nat → Int)
    (o : Nat) (ho : o < cfg.output_count) :
    -127 ≤ evalPureInt cfg W S P B F0 inQ7 o ∧
      evalPureInt cfg W S P B F0 inQ7 o ≤ 127 := by
  unfold evalPureInt
  rw [ite_eq_left ho]
  exact FiberFold.intTanh64Fast_bounds _

theorem ff_stepWaveWords_protected (idxs : List Nat) (words : Nat → Int) :
    ∀ j : Nat, 2 * PROTECTED_BASE ≤ j → j < 2 * PROTECTED_STOP →
      stepWaveWords idxs words j = words j := by
  exact FiberFold.stepWaveWords_protected idxs words

def isqrtStep (v x : Nat) : Nat := (x + v / x) / 2

def isqrtAux (v : Nat) : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | f + 1, x, y => if y < x then isqrtAux v f y (isqrtStep v y) else x

def isqrtInt (v : Nat) : Nat :=
  if v = 0 then 0 else isqrtAux v v v ((v + 1) / 2)

def updateAt (f : Nat → Int) (i : Nat) (v : Int) : Nat → Int :=
  fun k => if k = i then v else f k

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def pairUpdate (f : Nat → Int) (i j : Nat) (d : Int) : Nat → Int :=
  updateAt (updateAt f i (f i + d)) j (f j - d)

private theorem isqrtAux_eq (v f x y : Nat) :
    isqrtAux v f x y = FiberFold.isqrtAux v f x y := by
  induction f generalizing x y with
  | zero => rfl
  | succ f ih =>
      unfold isqrtAux FiberFold.isqrtAux
      split
      · exact ih y (isqrtStep v y)
      · rfl

theorem ff_isqrtInt_spec (v : Nat) :
    let r := isqrtInt v
    r * r ≤ v ∧ v < (r + 1) * (r + 1) := by
  have heq : isqrtInt v = FiberFold.isqrtInt v := by
    unfold isqrtInt FiberFold.isqrtInt
    split
    · rfl
    · exact isqrtAux_eq v v v ((v + 1) / 2)
  change isqrtInt v * isqrtInt v ≤ v ∧ v < (isqrtInt v + 1) * (isqrtInt v + 1)
  rw [heq]
  exact FiberFold.isqrtInt_spec v

private theorem sumRange_eq (n : Nat) (f : Nat → Int) :
    sumRange n f = FiberFold.sumRange n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      unfold sumRange FiberFold.sumRange
      rw [ih]

private theorem fold_pairUpdate_eq (f : Nat → Int) (pairs : List (Nat × Nat × Int)) :
    pairs.foldl (fun g p => pairUpdate g p.1 p.2.1 p.2.2) f =
      pairs.foldl (fun g p => FiberFold.pairUpdate g p.1 p.2.1 p.2.2) f := by
  induction pairs generalizing f with
  | nil => rfl
  | cons p rest ih =>
      rw [List.foldl_cons, List.foldl_cons]
      exact ih (pairUpdate f p.1 p.2.1 p.2.2)

theorem ff_fold_pairUpdate_sumRange (n : Nat) (f : Nat → Int) :
    ∀ (pairs : List (Nat × Nat × Int)),
      (∀ p ∈ pairs, p.1 < n ∧ p.2.1 < n ∧ p.1 ≠ p.2.1) →
      sumRange n (pairs.foldl
        (fun f p => pairUpdate f p.1 p.2.1 p.2.2) f) = sumRange n f := by
  intro pairs hp
  rw [sumRange_eq, sumRange_eq, fold_pairUpdate_eq]
  exact FiberFold.fold_pairUpdate_sumRange n f pairs hp

noncomputable def f_atp (Km : ℝ) (a : ℝ) : ℝ := a / (a + Km)

noncomputable def protStep (K R Φ m : ℝ) : ℝ :=
  max 0 (m + Φ - R * m / (m + K))

noncomputable def protSeq (K R Φ : ℝ) : ℝ → Nat → ℝ
  | m0, 0 => m0
  | m0, t + 1 => protStep K R Φ (protSeq K R Φ m0 t)

noncomputable def thetaClog (K O : ℝ) : ℝ := O / (O + K)

noncomputable def Rprot (k f C K O : ℝ) : ℝ := k * f * (1 - thetaClog K O) * C

noncomputable def misfoldFlux (B k : ℝ) : ℝ :=
  k * 0.14 * (0.55 + 0.45 * k ^ (1.35 : ℝ)) * B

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

noncomputable def distW (w : Fin 3 → ℝ) (x y : ℝ × ℝ × ℝ) : ℝ :=
  max (|x.1 - y.1| / w 0) (max (|x.2.1 - y.2.1| / w 1) (|x.2.2 - y.2.2| / w 2))

def orbit {α : Type} (f : α → α) (x : α) : Nat → α
  | 0 => x
  | t + 1 => orbit f (f x) t

noncomputable def cwA : Fin 3 → ℝ := ![1, 1 / 1000, 1 / 1000]
noncomputable def cwB : Fin 3 → ℝ := ![1 / 20, 3 / 5, 1]
noncomputable def initHealthy : ℝ × ℝ × ℝ := (4 / 7 + 1 / 2000, 1 / 1000000, 0)
noncomputable def initClogged : ℝ × ℝ × ℝ := (8 / 7 + 1 / 40000, 1, 1 + 1 / 2000)

private theorem protSeq_eq (K R Φ m0 : ℝ) (t : Nat) :
    protSeq K R Φ m0 t = FiberFold.protSeq K R Φ m0 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      unfold protSeq FiberFold.protSeq
      rw [ih]
      rfl

private theorem orbit_eq {α : Type} (f : α → α) (x : α) (t : Nat) :
    orbit f x t = FiberFold.orbit f x t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
      unfold orbit FiberFold.orbit
      exact ih (f x)

private theorem knowlesMap_eq (x : ℝ × ℝ × ℝ) :
    knowlesMap knowlesParams x = FiberFold.knowlesMap FiberFold.knowlesParams x :=
  rfl

private theorem knowlesJacobian_eq (x : ℝ × ℝ × ℝ) :
    knowlesJacobian knowlesParams x = FiberFold.knowlesJacobian FiberFold.knowlesParams x :=
  rfl

private theorem knowlesHealthy_eq : knowlesHealthy = FiberFold.knowlesHealthy := rfl
private theorem knowlesClogged_eq : knowlesClogged = FiberFold.knowlesClogged := rfl
private theorem knowlesWeightHealthy_eq :
    knowlesWeightHealthy = FiberFold.knowlesWeightHealthy := rfl
private theorem knowlesWeightClogged_eq :
    knowlesWeightClogged = FiberFold.knowlesWeightClogged := rfl
private theorem cwA_eq : cwA = FiberFold.cwA := rfl
private theorem cwB_eq : cwB = FiberFold.cwB := rfl
private theorem initHealthy_eq : initHealthy = FiberFold.initHealthy := rfl
private theorem initClogged_eq : initClogged = FiberFold.initClogged := rfl
private theorem distW_eq (w : Fin 3 → ℝ) (x y : ℝ × ℝ × ℝ) :
    distW w x y = FiberFold.distW w x y := rfl

theorem ff_jensen_atp_penalty {Km : ℝ} (hKm : 0 < Km) {n : Nat} (hn : 2 ≤ n)
    (a : Fin n → ℝ) (hpos : ∀ i, 0 < a i)
    (hnc : ∃ i j, a i ≠ a j) :
    (∑ i, f_atp Km (a i)) / n < f_atp Km ((∑ i, a i) / n) :=
  FiberFold.jensen_atp_penalty hKm hn a hpos hnc

theorem ff_proteostasis_subcritical {K R Φ c m0 : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hc : 0 < c) (hΛ : Φ / R < c / (c + K)) (hstep : R / K ≤ 1)
    (hm00 : 0 ≤ m0) (hm0 : m0 ≤ c) :
    (∀ t, 0 ≤ protSeq K R Φ m0 t ∧ protSeq K R Φ m0 t ≤ c) ∧
      (∀ t, max 0 (protSeq K R Φ m0 t - c) ^ 2 = 0) := by
  have h := FiberFold.proteostasis_subcritical hK hR hc hΛ hstep hm00 hm0
  refine ⟨fun t => ?_, fun t => ?_⟩
  · rw [protSeq_eq]; exact h.1 t
  · rw [protSeq_eq]; exact h.2 t

theorem ff_Rprot_strictAnti {k f C K : ℝ} (hk : 0 < k) (hf : 0 < f) (hC : 0 < C)
    (hK : 0 < K) : StrictAntiOn (Rprot k f C K) (Set.Ici 0) :=
  FiberFold.Rprot_strictAnti hk hf hC hK

theorem ff_viable_domain_downward {B R T k1 k2 : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hk1 : 0 < k1) (h12 : k1 ≤ k2)
    (h : misfoldFlux B k2 / R < T) : misfoldFlux B k1 / R < T :=
  FiberFold.viable_domain_downward hB hR hk1 h12 h

theorem ff_knowles_full_two_stable_fixed_points :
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
        ‖lam‖ < 1) := by
  have h := FiberFold.knowles_full_two_stable_fixed_points
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [knowlesMap_eq, knowlesHealthy_eq]; exact h.1
  · rw [knowlesMap_eq, knowlesClogged_eq]; exact h.2.1
  · rw [knowlesHealthy_eq, knowlesClogged_eq]; exact h.2.2.1
  · intro i
    have hi := h.2.2.2.1 i
    simp only [knowlesJacobian_eq, knowlesHealthy_eq, knowlesWeightHealthy_eq]
    exact hi
  · intro i
    have hi := h.2.2.2.2.1 i
    simp only [knowlesJacobian_eq, knowlesClogged_eq, knowlesWeightClogged_eq]
    exact hi
  · intro lam v hv heig
    refine h.2.2.2.2.2.1 lam v hv (fun i => ?_)
    have hi := heig i
    simpa only [knowlesJacobian_eq, knowlesHealthy_eq] using hi
  · intro lam v hv heig
    refine h.2.2.2.2.2.2 lam v hv (fun i => ?_)
    have hi := heig i
    simpa only [knowlesJacobian_eq, knowlesClogged_eq] using hi

theorem ff_knowles_path_dependent_hysteresis :
    knowlesHealthy ≠ knowlesClogged ∧ initHealthy ≠ initClogged ∧
      (∀ t, distW cwA (orbit (knowlesMap knowlesParams) initHealthy t) knowlesHealthy ≤
        (2 / 3) ^ t * distW cwA initHealthy knowlesHealthy) ∧
      (∀ t, distW cwB (orbit (knowlesMap knowlesParams) initClogged t) knowlesClogged ≤
        (3 / 4) ^ t * distW cwB initClogged knowlesClogged) := by
  have h := FiberFold.knowles_path_dependent_hysteresis
  refine ⟨?_, ?_, fun t => ?_, fun t => ?_⟩
  · rw [knowlesHealthy_eq, knowlesClogged_eq]; exact h.1
  · rw [initHealthy_eq, initClogged_eq]; exact h.2.1
  · rw [distW_eq, distW_eq, orbit_eq]
    simp only [cwA_eq, initHealthy_eq, knowlesHealthy_eq]
    exact h.2.2.1 t
  · rw [distW_eq, distW_eq, orbit_eq]
    simp only [cwB_eq, initClogged_eq, knowlesClogged_eq]
    exact h.2.2.2 t

end FiberFoldChallenge
