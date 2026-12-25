import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! Closing splice in the finite sewing argument. Each old cycle contributes
one chosen arrow source. A permutation R cycles exactly these sources, so the
new successor Q = P * R rotates their targets. -/
namespace RecurrenceFormal.FinalSplice

open Equiv

variable {X : Type*} [Finite X]
variable {P Q R : Perm X} {S : Set X}

/-- Follow unchanged arrows to the first chosen point on an old orbit. -/
theorem meet_first_mark
    (hunchanged : ∀ x ∉ S, Q x = P x) {x m : X} (hm : m ∈ S)
    (hreach : P.SameCycle x m) :
    ∃ a ∈ S, P.SameCycle x a ∧ Q.SameCycle x a := by
  obtain ⟨n, hn⟩ := hreach.exists_nat_pow_eq
  suffices aux : ∀ (n : ℕ) (x : X), (P ^ n) x = m →
      ∃ a ∈ S, P.SameCycle x a ∧ Q.SameCycle x a from aux n x hn
  intro n
  induction n with
  | zero =>
      intro x hx
      rw [pow_zero, Perm.one_apply] at hx
      subst x
      exact ⟨m, hm, .rfl, .rfl⟩
  | succ n ih =>
      intro x hx
      by_cases hxs : x ∈ S
      · exact ⟨x, hxs, .rfl, .rfl⟩
      have hp : (P ^ n) (P x) = m := by
        simpa only [pow_succ, Perm.mul_apply] using hx
      obtain ⟨a, ha, hP, hQ⟩ := ih (P x) hp
      rw [← hunchanged x hxs] at hQ
      exact ⟨a, ha, Perm.sameCycle_apply_left.mp hP, Perm.sameCycle_apply_left.mp hQ⟩

/-- In a finite permutation, one simultaneous cyclic permutation of the
targets of one chosen arrow per old cycle makes the successor transitive.
The chosen source of a marked arrow is the element of S. -/
theorem rotate_targets_single_orbit
    (hcover : ∀ x, ∃ m ∈ S, P.SameCycle x m)
    (hunique : ∀ {a b}, a ∈ S → b ∈ S → P.SameCycle a b → a = b)
    (hclosed : ∀ a ∈ S, R a ∈ S)
    (hfixed : ∀ a ∉ S, R a = a)
    (hcycle : ∀ {a b}, a ∈ S → b ∈ S → R.SameCycle a b) :
    ∀ x y, (P * R).SameCycle x y := by
  let Q := P * R
  have hunchanged : ∀ x ∉ S, Q x = P x := by
    intro x hx
    dsimp [Q]
    rw [hfixed x hx]
  have hstep : ∀ a ∈ S, Q.SameCycle a (R a) := by
    intro a ha
    have heq : Q a = P (R a) := rfl
    have hr : P.SameCycle (Q a) (R a) := by
      rw [heq, Perm.sameCycle_apply_left]
    obtain ⟨b, hb, hP, hQ⟩ :=
      meet_first_mark hunchanged (hclosed a ha) hr
    have hab : b = R a := hunique hb (hclosed a ha) (hP.symm.trans hr)
    subst b
    exact Perm.sameCycle_apply_left.mp hQ
  have hpow : ∀ (n : ℕ) (a : X), a ∈ S → Q.SameCycle a ((R ^ n) a) := by
    intro n
    induction n with
    | zero => intro a _; simpa only [pow_zero, Perm.one_apply] using (Perm.SameCycle.refl Q a)
    | succ n ih =>
        intro a ha
        rw [pow_succ, Perm.mul_apply]
        exact (hstep a ha).trans (ih (R a) (hclosed a ha))
  have hall : ∀ {a b}, a ∈ S → b ∈ S → Q.SameCycle a b := by
    intro a b ha hb
    obtain ⟨n, hn⟩ := (hcycle ha hb).exists_nat_pow_eq
    rw [← hn]
    exact hpow n a ha
  intro x y
  obtain ⟨mx, hx, hpx⟩ := hcover x
  obtain ⟨my, hy, hpy⟩ := hcover y
  obtain ⟨ax, hax, _, hqx⟩ := meet_first_mark hunchanged hx hpx
  obtain ⟨ay, hay, _, hqy⟩ := meet_first_mark hunchanged hy hpy
  exact hqx.trans ((hall hax hay).trans hqy.symm)

omit [Finite X] in
/-- The target rotation is local even when old cycles have different sizes. -/
theorem rotate_targets_unmarked (hfixed : ∀ a ∉ S, R a = a) {a : X} (ha : a ∉ S) :
    (P * R) a = P a := by rw [Perm.mul_apply, hfixed a ha]

end RecurrenceFormal.FinalSplice

#print axioms RecurrenceFormal.FinalSplice.rotate_targets_single_orbit
