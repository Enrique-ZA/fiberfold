namespace FiberFold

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

theorem iterate_succ {α : Type} (f : α → α) (n : Nat) (x : α) :
    iterate f (n + 1) x = f (iterate f n x) := rfl

def NestedBiologicalCA.stepN (A : NestedBiologicalCA V S Theta)
    (k : Nat) (s : V → S) : V → S :=
  iterate A.step k s

theorem NestedBiologicalCA.stepN_succ (A : NestedBiologicalCA V S Theta)
    (k : Nat) (s : V → S) :
    A.stepN (k + 1) s = A.step (A.stepN k s) := rfl

inductive Path {V : Type} (E : V → V → Prop) : Nat → V → V → Prop
  | nil (a : V) : Path E 0 a a
  | cons {n : Nat} {a b c : V} : Path E n a b → E b c → Path E (n + 1) a c

namespace Path

theorem append {V : Type} {E : V → V → Prop} {n m : Nat} {a b c : V}
    (h1 : Path E n a b) (h2 : Path E m b c) : Path E (n + m) a c :=
  match h2 with
  | Path.nil _ => h1
  | Path.cons h2' hstep => Path.cons (append h1 h2') hstep

end Path

def Ball {V : Type} (E : V → V → Prop) (w : V) (k : Nat) (u : V) : Prop :=
  ∃ n, n ≤ k ∧ Path E n w u

theorem Ball.mono {V : Type} {E : V → V → Prop} {w u : V} {k k' : Nat}
    (h : k ≤ k') (hb : Ball E w k u) : Ball E w k' u := by
  rcases hb with ⟨n, hn, hp⟩
  exact ⟨n, by omega, hp⟩

theorem Ball.refl {V : Type} {E : V → V → Prop} (w : V) (k : Nat) :
    Ball E w k w :=
  ⟨0, by omega, Path.nil w⟩

theorem Ball.step {V : Type} {E : V → V → Prop} {w u v : V} {k : Nat}
    (hb : Ball E w k u) (he : E u v) : Ball E w (k + 1) v := by
  rcases hb with ⟨n, hn, hp⟩
  exact ⟨n + 1, by omega, Path.cons hp he⟩

theorem Ball.of_neighbor {V : Type} {E : V → V → Prop}
    (hsym : ∀ a b, E a b → E b a) {u w : V} (h : u = w ∨ E u w)
    {k : Nat} {v : V} (hb : Ball E u k v) : Ball E w (k + 1) v := by
  rcases hb with ⟨n, hn, hp⟩
  rcases h with rfl | huw
  · exact ⟨n, by omega, hp⟩
  · have hwu : E w u := hsym u w huw
    have hpath : Path E (1 + n) w v :=
      Path.append (n := 1) (m := n) (Path.cons (Path.nil w) hwu) hp
    exact ⟨n + 1, by omega, by simpa [Nat.one_add] using hpath⟩

theorem lightCone {V S Theta : Type} (A : NestedBiologicalCA V S Theta) :
    ∀ (k : Nat) (s s' : V → S) (w : V),
      (∀ u, Ball A.E w k u → s u = s' u) →
      A.stepN k s w = A.stepN k s' w := by
  intro k
  induction k with
  | zero =>
      intro s s' w h
      exact h w (Ball.refl w 0)
  | succ k ih =>
      intro s s' w h
      rw [NestedBiologicalCA.stepN_succ, NestedBiologicalCA.stepN_succ]
      show A.localRule A.thetaDNA (A.stepN k s) w =
        A.localRule A.thetaDNA (A.stepN k s') w
      exact A.locality A.thetaDNA _ _ w (fun u hu => ih s s' u (fun z hz =>
        h z (Ball.of_neighbor A.symmetric hu hz)))

structure TimeCA (V S : Type) where
  E : Nat → V → V → Prop
  rule : Nat → (V → S) → V → S
  locality : ∀ t (s s' : V → S) (v : V),
    (∀ u, u = v ∨ E t u v → s u = s' u) → rule t s v = rule t s' v

inductive Causal {V : Type} (E : Nat → V → V → Prop) : Nat → Nat → V → V → Prop
  | refl (t : Nat) (v : V) : Causal E t 0 v v
  | step {t k : Nat} {a b c : V} : Causal E t k a b →
      (b = c ∨ E (t + k) b c) → Causal E t (k + 1) a c

namespace Causal

theorem stay {V : Type} {E : Nat → V → V → Prop} {t n : Nat} {a b : V}
    (h : Causal E t n a b) : Causal E t (n + 1) a b :=
  Causal.step h (Or.inl rfl)

theorem mono {V : Type} {E : Nat → V → V → Prop} {t n m : Nat} {a b : V}
    (h : n ≤ m) (hc : Causal E t n a b) : Causal E t m a b := by
  induction m with
  | zero =>
      have : n = 0 := by omega
      subst this
      exact hc
  | succ m ih =>
      by_cases hm : n ≤ m
      · exact stay (ih hm)
      · have : n = m + 1 := by omega
        subst this
        exact hc

end Causal

def TimeCA.run {V S : Type} (A : TimeCA V S) (t0 : Nat) :
    Nat → (V → S) → V → S
  | 0, s => s
  | k + 1, s => fun v => A.rule (t0 + k) (A.run t0 k s) v

theorem run_agrees_of_no_causal {V S : Type} (A : TimeCA V S)
    (k t0 : Nat) (s s' : V → S) (Av Bv : V → Prop)
    (hagree : ∀ u, ¬ Av u → s u = s' u)
    (hno : ∀ n u v, n ≤ k → Av u → Bv v → Causal A.E t0 n u v → False) :
    ∀ v, Bv v → A.run t0 k s v = A.run t0 k s' v := by
  revert t0 s s' Av Bv hagree hno
  induction k with
  | zero =>
      intro t0 s s' Av Bv hagree hno v hBv
      have hnotA : ¬ Av v := by
        intro ha
        exact hno 0 v v (by omega) ha hBv (Causal.refl t0 v)
      exact hagree v hnotA
  | succ k ih =>
      intro t0 s s' Av Bv hagree hno v hBv
      show A.rule (t0 + k) (A.run t0 k s) v = A.rule (t0 + k) (A.run t0 k s') v
      apply A.locality
      intro u hu
      refine ih t0 s s' Av (fun z => z = u) hagree ?_ u rfl
      intro n a b hn ha hb hc
      rw [hb] at hc
      have hpad : Causal A.E t0 k a u := Causal.mono (by omega) hc
      have hstep : Causal A.E t0 (k + 1) a v := Causal.step hpad hu
      exact hno (k + 1) a v (by omega) ha hBv hstep

theorem firewall_blocking {V S : Type} (A : TimeCA V S)
    (k t0 : Nat) (Av Bv : V → Prop) (s s' : V → S)
    (hagree : ∀ u, ¬ Av u → s u = s' u)
    (hdisconnect : ∀ n u v, n ≤ k → Av u → Bv v → Causal A.E t0 n u v → False) :
    ∀ v, Bv v → A.run t0 k s v = A.run t0 k s' v :=
  run_agrees_of_no_causal A k t0 s s' Av Bv hagree hdisconnect

theorem patch_transplant {V S : Type} {E' : V → V → Prop}
    {Phi : (V → S) → V → S}
    (hloc : ∀ (s s' : V → S) (v : V),
      (∀ u, u = v ∨ E' u v → s u = s' u) → Phi s v = Phi s' v)
    {H boundary : V → Prop} {s s' : V → S}
    (hatt : ∀ v, H v → Phi s v = s v)
    (hclosed : ∀ v, H v → ∀ u, u = v ∨ E' u v → H u ∨ boundary u)
    (hagree : ∀ u, H u ∨ boundary u → s' u = s u) :
    ∀ v, H v → Phi s' v = s v := by
  intro v hv
  rw [← hatt v hv]
  exact hloc s' s v (fun u hu => hagree u (hclosed v hv u hu))

def Reachable {V : Type} (E : V → V → Prop) (a b : V) : Prop :=
  ∃ n, Path E n a b

theorem percolation_cutoff {V S Theta : Type}
    (A : NestedBiologicalCA V S Theta) {u v : V}
    (hsep : ¬ Reachable A.E v u) (k : Nat) (s s' : V → S)
    (hagree : ∀ w, w ≠ u → s w = s' w) :
    A.stepN k s v = A.stepN k s' v := by
  apply lightCone A k s s' v
  intro w hw
  apply hagree
  intro hwu
  subst hwu
  rcases hw with ⟨n, hn, hp⟩
  exact hsep ⟨n, hp⟩

end FiberFold
