import FiberFold.QuantumLattice

namespace FiberFold

def isqrtStep (v x : Nat) : Nat := (x + v / x) / 2

theorem isqrt_key (x r : Nat) (h1 : r ≤ x) (h2 : x ≤ 2 * r) :
    x * (2 * r - x) ≤ r * r := by
  let d := x - r
  have hx : x = r + d := by omega
  have hd : d ≤ r := by omega
  have h2' : 2 * r - x = r - d := by omega
  have hrd : r * d ≤ r * r := Nat.mul_le_mul_left r hd
  have hkey : x * (2 * r - x) = r * r - d * d := by
    calc x * (2 * r - x) = (r + d) * (2 * r - x) := congrArg (fun z => z * (2 * r - x)) hx
      _ = (r + d) * (r - d) := congrArg ((r + d) * ·) h2'
      _ = r * (r - d) + d * (r - d) := Nat.add_mul ..
      _ = (r * r - r * d) + (d * r - d * d) := by
        rw [Nat.mul_sub r r d, Nat.mul_sub d r d]
      _ = (r * r - r * d) + (r * d - d * d) := by rw [Nat.mul_comm d r]
      _ = r * r - d * d := by
        rw [← Nat.add_sub_assoc (Nat.mul_le_mul_right d hd), Nat.sub_add_cancel hrd]
  rw [hkey]
  exact Nat.sub_le _ _

theorem isqrtStep_ge_sqrt (v x : Nat) (hx : Nat.sqrt v ≤ x) :
    Nat.sqrt v ≤ isqrtStep v x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hr0 : Nat.sqrt v = 0 := by omega
    simp [isqrtStep, hr0]
  · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
    rw [isqrtStep, Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    have hr2 : Nat.sqrt v * Nat.sqrt v ≤ v := Nat.sqrt_le v
    by_cases h2r : x ≤ 2 * Nat.sqrt v
    · have hkey : x * (2 * Nat.sqrt v - x) ≤ Nat.sqrt v * Nat.sqrt v :=
        isqrt_key x (Nat.sqrt v) hx h2r
      have hv : x * (2 * Nat.sqrt v - x) ≤ v := Nat.le_trans hkey hr2
      have hdiv : 2 * Nat.sqrt v - x ≤ v / x := by
        rw [Nat.le_div_iff_mul_le hxpos]
        rwa [Nat.mul_comm]
      omega
    · have hx2 : 2 * Nat.sqrt v ≤ x := by omega
      have h2rle : Nat.sqrt v * 2 ≤ x := by omega
      exact Nat.le_trans h2rle (Nat.le_add_right x (v / x))

theorem isqrtStep_lt (v x : Nat) (hx : Nat.sqrt v < x) : isqrtStep v x < x := by
  have hxpos : 0 < x := by omega
  have h1 : v < (Nat.sqrt v + 1) * (Nat.sqrt v + 1) := Nat.lt_succ_sqrt v
  have h2 : Nat.sqrt v + 1 ≤ x := by omega
  have h3 : (Nat.sqrt v + 1) * (Nat.sqrt v + 1) ≤ x * x := Nat.mul_le_mul h2 h2
  have hvx : v < x * x := Nat.lt_of_lt_of_le h1 h3
  have hdiv : v / x < x := by
    rw [Nat.div_lt_iff_lt_mul hxpos]
    exact hvx
  rw [isqrtStep, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
  omega

def isqrtAux (v : Nat) : Nat → Nat → Nat → Nat
  | 0, x, _ => x
  | f + 1, x, y => if y < x then isqrtAux v f y (isqrtStep v y) else x

theorem isqrtAux_spec (v : Nat) :
    ∀ f x y, Nat.sqrt v ≤ x → y = isqrtStep v x → x ≤ f + Nat.sqrt v →
      isqrtAux v f x y = Nat.sqrt v := by
  intro f
  induction f with
  | zero =>
      intro x y hx hy hf
      have hxr : x = Nat.sqrt v := by omega
      rw [hxr]
      rfl
  | succ f ih =>
      intro x y hx hy hf
      rw [isqrtAux]
      split
      · rename_i hguard
        have hyx : Nat.sqrt v ≤ y := by
          rw [hy]
          exact isqrtStep_ge_sqrt v x hx
        have hyfuel : y ≤ f + Nat.sqrt v := by omega
        exact ih y (isqrtStep v y) hyx rfl hyfuel
      · rename_i hguard
        have hxr : x = Nat.sqrt v := by
          by_cases hlt : Nat.sqrt v < x
          · exfalso
            have hstep : isqrtStep v x < x := isqrtStep_lt v x hlt
            rw [hy] at hguard
            omega
          · omega
        rw [hxr]

def isqrtInt (v : Nat) : Nat :=
  if v = 0 then 0 else isqrtAux v v v ((v + 1) / 2)

theorem sqrt_le_self {v : Nat} (hv : 0 < v) : Nat.sqrt v ≤ v := by
  rw [← Nat.mul_self_le_mul_self_iff]
  have hvv : v ≤ v * v := by
    have h := Nat.mul_le_mul_left v (show 1 ≤ v from hv)
    simpa using h
  exact Nat.le_trans (Nat.sqrt_le v) hvv

theorem isqrtInt_spec (v : Nat) :
    let r := isqrtInt v
    r * r ≤ v ∧ v < (r + 1) * (r + 1) := by
  by_cases hv : v = 0
  · subst hv
    simp [isqrtInt]
  · have hvpos : 0 < v := Nat.pos_of_ne_zero hv
    have hinit : (v + 1) / 2 = isqrtStep v v := by
      rw [isqrtStep, Nat.div_self hvpos]
    have h := isqrtAux_spec v v v ((v + 1) / 2) (sqrt_le_self hvpos) hinit (by omega)
    simp only [isqrtInt, ite_eq_right hv]
    rw [h]
    exact ⟨Nat.sqrt_le v, Nat.lt_succ_sqrt v⟩

def updateAt (f : Nat → Int) (i : Nat) (v : Int) : Nat → Int :=
  fun k => if k = i then v else f k

theorem updateAt_same (f : Nat → Int) (i : Nat) (v : Int) : updateAt f i v i = v := by
  simp [updateAt]

theorem updateAt_other {f : Nat → Int} {i j : Nat} {v : Int} (h : j ≠ i) :
    updateAt f i v j = f j := by
  simp [updateAt, h]

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Int}
    (h : ∀ k, k < n → f k = g k) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [sumRange_succ, sumRange_succ, ih (by intro k hk; exact h k (by omega))]
      rw [h n (by omega)]

theorem sumRange_updateAt (n i : Nat) (hi : i < n) (f : Nat → Int) (v : Int) :
    sumRange n (updateAt f i v) = sumRange n f - f i + v := by
  induction n with
  | zero => omega
  | succ n ih =>
      rw [sumRange_succ, sumRange_succ]
      by_cases hin : i = n
      · rw [hin]
        have hcongr : sumRange n (updateAt f n v) = sumRange n f :=
          sumRange_congr (by
            intro k hk
            exact updateAt_other (by omega))
        rw [hcongr, updateAt_same]
        omega
      · have hi' : i < n := by omega
        rw [ih hi', updateAt_other (by omega : n ≠ i)]
        omega

def pairUpdate (f : Nat → Int) (i j : Nat) (d : Int) : Nat → Int :=
  updateAt (updateAt f i (f i + d)) j (f j - d)

theorem pairUpdate_sumRange (n i j : Nat) (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (f : Nat → Int) (d : Int) :
    sumRange n (pairUpdate f i j d) = sumRange n f := by
  unfold pairUpdate
  rw [sumRange_updateAt n j hj]
  rw [updateAt_other (by omega : j ≠ i)]
  rw [sumRange_updateAt n i hi]
  omega

theorem fold_pairUpdate_sumRange (n : Nat) (f : Nat → Int) :
    ∀ (pairs : List (Nat × Nat × Int)),
      (∀ p ∈ pairs, p.1 < n ∧ p.2.1 < n ∧ p.1 ≠ p.2.1) →
      sumRange n (pairs.foldl
        (fun f p => pairUpdate f p.1 p.2.1 p.2.2) f) = sumRange n f := by
  intro pairs
  induction pairs generalizing f with
  | nil => intro _; rfl
  | cons p rest ih =>
      intro hp
      rw [List.foldl_cons]
      rw [ih (pairUpdate f p.1 p.2.1 p.2.2)
        (by intro q hq; exact hp q (List.mem_cons_of_mem _ hq))]
      exact pairUpdate_sumRange n p.1 p.2.1
        (hp p List.mem_cons_self).1
        (hp p List.mem_cons_self).2.1
        (hp p List.mem_cons_self).2.2 f p.2.2

end FiberFold
