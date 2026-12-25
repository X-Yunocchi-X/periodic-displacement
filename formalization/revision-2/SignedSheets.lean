import SignedIncidence

/-! Instantiate signed sewing on copied sheets. The distinguished generator's
new arrows have exactly the expected donor-return dynamics, not an assumed
formula about an unrelated permutation. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {G X S : Type*}

def sheetMatch (h : S → Perm X) (t : Perm S) : Perm (X × S) where
  toFun x := (h x.2 x.1, t x.2)
  invFun x := ((h (t.symm x.2)).symm x.1, t.symm x.2)
  left_inv x := by simp
  right_inv x := by simp

def sheetMarking (p : G → Perm X) (a b : G → Set X) (h : G → S → Perm X)
    (t : Perm S) (hA : ∀ g s, Preserves (h g s) (a g))
    (hB : ∀ g s, Preserves (h g s) (b g))
    (hSep : ∀ g x, x ∈ a g → x ∉ b g) : Marking G (X × S) where
  original g := (p g).prodCongr (Equiv.refl S)
  matching g := sheetMatch (h g) t
  highTarget g := {y | y.1 ∈ a g}
  highSource g := {y | y.1 ∈ b g}
  targetPres g x := hA g x.2 x.1
  sourcePres g x := hB g x.2 x.1
  separated g x := hSep g x.1

variable (p : G → Perm X) (a b : G → Set X) (h : G → S → Perm X)
variable (t : Perm S) (hA : ∀ g s, Preserves (h g s) (a g))
variable (hB : ∀ g s, Preserves (h g s) (b g))
variable (hSep : ∀ g x, x ∈ a g → x ∉ b g)

theorem sheet_target_update (g : G) (x : X) (s : S) (hx : x ∈ a g) :
    (sheetMarking p a b h t hA hB hSep).update g (x,s) = (p g (h g s x), t s) :=
  (sheetMarking p a b h t hA hB hSep).switch_target g (x,s) hx

theorem sheet_unmarked_update (g : G) (x : X) (s : S) (ha : x ∉ a g) (hb : x ∉ b g) :
    (sheetMarking p a b h t hA hB hSep).update g (x,s) = (p g x,s) :=
  (sheetMarking p a b h t hA hB hSep).fix_unmarked g (x,s) ha hb

/-- Distinguished letters with only high-target marks realize exactly the
Dynamics hypothesis of the first-return theorem (the two component equalities
are stated without importing that theorem). -/
theorem donor_dynamics (g : G) (honly : b g = ∅) :
    (∀ x ∉ a g, ∀ s, (sheetMarking p a b h t hA hB hSep).update g (x,s) = (p g x,s)) ∧
    (∀ x ∈ a g, ∀ s, (sheetMarking p a b h t hA hB hSep).update g (x,s) =
      (p g (h g s x), t s)) :=
  ⟨fun x hx s => sheet_unmarked_update p a b h t hA hB hSep g x s hx (by simp [honly]),
    fun x hx s => sheet_target_update p a b h t hA hB hSep g x s hx⟩

theorem restrict_eq_if_fixed_outside (R : Perm X) (A : Set X) (hR : Preserves R A)
    (hfix : ∀ x ∉ A, R x = x) : restrictPerm R A hR = R := by
  ext x
  by_cases hx : x ∈ A
  · exact restrict_mem _ _ _ hx
  · rw [restrict_not_mem _ _ _ hx, hfix x hx]

theorem restrict_empty (R : Perm X) (hR : Preserves R ∅) :
    restrictPerm R ∅ hR = 1 := by
  ext x
  exact restrict_not_mem _ _ _ (Set.not_mem_empty x)

/-- A closing protected-chart switch with high targets is literally
old successor times the rotation, not merely another single-cycle permutation. -/
theorem rotate_is_exact_update (m : Marking G X) (g : G)
    (honly : m.highSource g = ∅)
    (hfix : ∀ x ∉ m.highTarget g, m.matching g x = x) :
    m.update g = m.original g * m.matching g := by
  unfold Marking.update
  rw [restrict_eq_if_fixed_outside _ _ _ hfix]
  have he : restrictPerm (m.matching g) (m.highSource g) (m.sourcePres g) = 1 := by
    ext x
    exact restrict_not_mem _ _ _ (show x ∉ m.highSource g by simp [honly])
  rw [he, inv_one, mul_one]

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.donor_dynamics
#print axioms RecurrenceFormal.SignedSewing.rotate_is_exact_update
