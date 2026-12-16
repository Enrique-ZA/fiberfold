import FiberFold.QuantumLattice

namespace FiberFold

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

theorem setAt_same (f : Nat → Int) (i : Nat) (v : Int) : setAt f i v i = v := by
  simp [setAt]

theorem setAt_other {f : Nat → Int} {i j : Nat} {v : Int} (h : j ≠ i) :
    setAt f i v j = f j := by
  simp [setAt, h]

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

theorem mixLoop_zero (f : (Nat → Int) → Nat → Int) (st : Nat → Int) :
    mixLoop 0 f st = st := rfl

theorem mixLoop_succ (n : Nat) (f : (Nat → Int) → Nat → Int) (st : Nat → Int) :
    mixLoop (n + 1) f st = mixLoop n f (f st) := rfl

theorem mixLoop_add (m n : Nat) (f : (Nat → Int) → Nat → Int) (st : Nat → Int) :
    mixLoop (m + n) f st = mixLoop n f (mixLoop m f st) := by
  induction m generalizing st with
  | zero => rw [Nat.zero_add, mixLoop_zero]
  | succ m ih =>
      rw [Nat.succ_add, mixLoop_succ, ih, mixLoop_succ]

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

theorem evalPureInt_deterministic {cfg₁ cfg₂ : FBConfig}
    {W₁ W₂ : Nat → Int} {S₁ S₂ : Nat → Nat} {P₁ P₂ : Nat → Int}
    {B₁ B₂ : Nat → Int} {F₁ F₂ : Nat → Int} {I₁ I₂ : Nat → Int}
    (hc : cfg₁ = cfg₂) (hW : W₁ = W₂) (hS : S₁ = S₂) (hP : P₁ = P₂)
    (hB : B₁ = B₂) (hF : F₁ = F₂) (hI : I₁ = I₂) :
    evalPureInt cfg₁ W₁ S₁ P₁ B₁ F₁ I₁ = evalPureInt cfg₂ W₂ S₂ P₂ B₂ F₂ I₂ := by
  subst hc hW hS hP hB hF hI
  rfl

theorem evalPureInt_out_q7_bounds (cfg : FBConfig) (W : Nat → Int) (S : Nat → Nat)
    (P : Nat → Int) (B : Nat → Int) (F0 : Nat → Int) (inQ7 : Nat → Int)
    (o : Nat) (ho : o < cfg.output_count) :
    -127 ≤ evalPureInt cfg W S P B F0 inQ7 o ∧
      evalPureInt cfg W S P B F0 inQ7 o ≤ 127 := by
  unfold evalPureInt
  rw [ite_eq_left ho]
  exact intTanh64Fast_bounds _

def stepNeuronInPlace (words : Nat → Int) (off : Nat) (w0 w1 : Int) : Nat → Int :=
  setAt (setAt words off w0) (off + 1) w1

theorem stepNeuronInPlace_untouched {words : Nat → Int} {off : Nat} {w0 w1 : Int}
    {j : Nat} (h1 : j ≠ off) (h2 : j ≠ off + 1) :
    stepNeuronInPlace words off w0 w1 j = words j := by
  simp [stepNeuronInPlace, setAt, h1, h2]

def stepWaveIndex (words : Nat → Int) (idx : Nat) : Nat → Int :=
  if idx < PROTECTED_BASE ∨ PROTECTED_STOP ≤ idx then
    stepNeuronInPlace words (2 * idx) (words (2 * idx) + 1) (words (2 * idx + 1) + 1)
  else words

def stepWaveWords (idxs : List Nat) (words : Nat → Int) : Nat → Int :=
  idxs.foldl stepWaveIndex words

theorem stepWaveWords_protected (idxs : List Nat) (words : Nat → Int) :
    ∀ j : Nat, 2 * PROTECTED_BASE ≤ j → j < 2 * PROTECTED_STOP →
      stepWaveWords idxs words j = words j := by
  induction idxs generalizing words with
  | nil => intro j _ _; rfl
  | cons idx rest ih =>
      intro j hj1 hj2
      have hstep : stepWaveIndex words idx j = words j := by
        unfold stepWaveIndex
        split
        · exact stepNeuronInPlace_untouched (by omega) (by omega)
        · rfl
      change stepWaveWords rest (stepWaveIndex words idx) j = words j
      rw [ih (stepWaveIndex words idx) j hj1 hj2, hstep]
