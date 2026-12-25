import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! A finite permutation and a positive first return on a set of marked
arrow sources. This file transfers return cycles and unique marked
representatives to the original permutation, without graph topology. -/
namespace RecurrenceFormal.ReturnMap

open Equiv

variable {X : Type*} {M : Set X} {p : Perm X} {r : Perm M}

/-- Positive lengths with no marked point strictly inside the return segment. -/
structure FirstReturn (p : Perm X) (r : Perm M) where
  len : M → ℕ
  pos : ∀ a, 0 < len a
  step : ∀ a : M, (p ^ len a) a.val = (r a).val
  first : ∀ (a : M) (j : ℕ), 0 < j → j < len a → (p ^ j) a.val ∉ M

theorem sameCycle_step (h : FirstReturn p r) (a : M) :
    p.SameCycle a.val (r a).val := by
  use (h.len a : ℤ)
  rw [zpow_natCast, h.step]

theorem sameCycle_pow (h : FirstReturn p r) (a : M) (n : ℕ) :
    p.SameCycle a.val ((r ^ n) a).val := by
  induction n generalizing a with
  | zero => exact .rfl
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply]
    exact (sameCycle_step h a).trans (ih (r a))

theorem sameCycle_extract (h : FirstReturn p r) (n : ℕ) (a b : M)
    (hab : (p ^ n) a.val = b.val) : r.SameCycle a b := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hz : n = 0
    · subst n
      simp only [pow_zero, Perm.one_apply] at hab
      rw [Subtype.ext hab]
    · have hn : 0 < n := Nat.pos_of_ne_zero hz
      have hback : h.len a ≤ n := by
        by_contra! hshort
        exact h.first a n hn hshort (hab ▸ b.property : (p ^ n) a.val ∈ M)
      have hrem : n - h.len a < n := Nat.sub_lt hn (h.pos a)
      have hstep : (p ^ (n - h.len a)) (r a).val = b.val := by
        rw [← h.step a, ← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hback]
        exact hab
      exact Perm.sameCycle_apply_left.mp (ih _ hrem _ hstep)

noncomputable section

open scoped Classical

variable [Finite X]

/-- Every marked vertex returns to the section in positive time, since a
finite permutation has finite order. -/
theorem positive_return (a : M) :
    ∃ j : ℕ, 0 < j ∧ (p ^ j) a.val ∈ M :=
  ⟨orderOf p, orderOf_pos _, by simp [pow_orderOf_eq_one, a.property]⟩

def firstLen (a : M) : Nat := Nat.find (positive_return (p := p) a)

theorem firstLen_spec (a : M) :
    0 < firstLen (p := p) a ∧ (p ^ firstLen (p := p) a) a.val ∈ M :=
  Nat.find_spec (positive_return (p := p) a)

theorem firstLen_min (a : M) {j : Nat} (hj : 0 < j) (hlt : j < firstLen (p := p) a) :
    (p ^ j) a.val ∉ M :=
  fun hm => (Nat.not_le_of_gt hlt) (Nat.find_min' (positive_return (p := p) a) ⟨hj, hm⟩)

def firstStep (a : M) : M :=
  ⟨(p ^ firstLen (p := p) a) a.val, (firstLen_spec (p := p) a).2⟩

theorem firstStep_injective : Function.Injective (firstStep (p := p) (M := M)) := by
  have directional : ∀ a b : M,
      firstLen (p := p) a ≤ firstLen (p := p) b →
      firstStep (p := p) a = firstStep (p := p) b → a = b := by
    intro a b hle he
    have hv : (p ^ firstLen (p := p) a) a.val =
        (p ^ firstLen (p := p) b) b.val := congrArg Subtype.val he
    have ha : a.val = (p ^ (firstLen (p := p) b - firstLen (p := p) a)) b.val := by
      apply (p ^ firstLen (p := p) a).injective
      rwa [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle]
    have hE : firstLen (p := p) a = firstLen (p := p) b := by
      by_contra hn
      have hlt := lt_of_le_of_ne hle hn
      have hlo := Nat.sub_pos_of_lt hlt
      have hhi := Nat.sub_lt ((firstLen_spec (p := p) b).1) ((firstLen_spec (p := p) a).1)
      exact firstLen_min (p := p) b hlo hhi (ha ▸ a.property)
    apply Subtype.ext
    simpa [hE] using ha
  intro a b h
  rcases le_total (firstLen (p := p) a) (firstLen (p := p) b) with hab | hba
  · exact directional a b hab h
  · exact (directional b a hba h.symm).symm

/-- The positive first-return map is itself a permutation of the marks. -/
def ofSection (p : Perm X) (M : Set X) : Perm M :=
  Equiv.ofBijective (firstStep (p := p)) ⟨firstStep_injective,
    Finite.surjective_of_injective firstStep_injective⟩

def ofSection_spec (p : Perm X) (M : Set X) : FirstReturn p (ofSection p M) where
  len := firstLen (p := p)
  pos a := (firstLen_spec (p := p) a).1
  step _ := rfl
  first a _ hj hlt := firstLen_min (p := p) a hj hlt

end

variable [Finite X]

/-- Return cycles coincide with the restrictions of the old orbits. -/
theorem sameCycle_iff (h : FirstReturn p r) (a b : M) :
    r.SameCycle a b ↔ p.SameCycle a.val b.val := by
  constructor
  · intro hr
    obtain ⟨n, hn⟩ := hr.exists_nat_pow_eq
    rw [← hn]
    exact sameCycle_pow h a n
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_extract h n a b hn

/-- Provided each old cycle meets the section, choosing a unique point per
return cycle chooses a unique point per old cycle. -/
theorem transfer_mark_selection (h : FirstReturn p r)
    (hhit : ∀ x : X, ∃ a : M, p.SameCycle x a.val)
    (U : Set M)
    (hcover : ∀ a : M, ∃ m ∈ U, r.SameCycle a m)
    (hunique : ∀ ⦃a b⦄, a ∈ U → b ∈ U → r.SameCycle a b → a = b) :
    let V : Set X := Subtype.val '' U
    (∀ x : X, ∃ m ∈ V, p.SameCycle x m) ∧
      (∀ ⦃a b⦄, a ∈ V → b ∈ V → p.SameCycle a b → a = b) := by
  dsimp only
  constructor
  · intro x
    obtain ⟨a, hxa⟩ := hhit x
    obtain ⟨m, hm, ham⟩ := hcover a
    exact ⟨m.val, ⟨m, hm, rfl⟩, hxa.trans ((sameCycle_iff h a m).mp ham)⟩
  · intro a b ha hb hab
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact congrArg Subtype.val (hunique ha' hb' ((sameCycle_iff h a' b').mpr hab))

end RecurrenceFormal.ReturnMap

#print axioms RecurrenceFormal.ReturnMap.ofSection_spec
#print axioms RecurrenceFormal.ReturnMap.sameCycle_iff
#print axioms RecurrenceFormal.ReturnMap.transfer_mark_selection
