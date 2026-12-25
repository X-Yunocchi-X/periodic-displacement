import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! Exact finite collision fiber counts. The p-adic lower bound on the
conjugacy orbit and the protected comparison conditions are separate.
This works with a real cyclic subgroup, not an enumeration truncated
before finding the subgroup's order. -/
namespace RecurrenceFormal.CollisionFiber

variable {G X : Type*} [Group G] [MulAction G X]
abbrev Fiber (a b : X) := {g : G // g • a = b}

def fiberEquiv (a b : X) (q : G) (hq : q • a = b) :
    Fiber (G := G) a b ≃ MulAction.stabilizer G b where
  toFun g := ⟨(g : G) * q⁻¹, by
    change ((g : G) * q⁻¹) • b = b
    have h : ((g : G) * q⁻¹) • b = (g : G) • a := by
      calc ((g : G) * q⁻¹) • b = ((g : G) * q⁻¹) • (q • a) :=
            congrArg (fun z : X => ((g : G) * q⁻¹) • z) hq.symm
        _ = (g : G) • a := by
          rw [← mul_smul]
          simp only [mul_assoc, inv_mul_cancel, mul_one]
    exact h.trans g.property⟩
  invFun h := ⟨(h : G)*q, by
    rw [mul_smul,hq]
    exact h.property⟩
  left_inv g := Subtype.ext (by simp)
  right_inv h := Subtype.ext (by simp)

theorem exact_fiber_count [Finite G] (a b : X) (q : G) (hq : q • a = b) :
    Nat.card (MulAction.orbit G b) * Nat.card (Fiber (G := G) a b) = Nat.card G := by
  classical
  letI := Fintype.ofFinite G
  letI : Fintype (MulAction.orbit G b) :=
    Fintype.ofSurjective (fun (g : G) => ⟨g • b, MulAction.mem_orbit_iff.mpr ⟨g,rfl⟩⟩) (by
      intro x
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp x.property
      exact ⟨g,Subtype.ext hg⟩)
  letI := Fintype.ofFinite (MulAction.stabilizer G b)
  rw [Nat.card_congr (fiberEquiv a b q hq)]
  simpa only [Nat.card_eq_fintype_card] using
    (MulAction.card_orbit_mul_card_stabilizer_eq_card_group (α := G) b)

theorem fiber_times_orbit_bound [Finite G] (a b : X) (K : ℕ)
    (bound : K ≤ Nat.card (MulAction.orbit G b)) :
    K * Nat.card (Fiber (G := G) a b) ≤ Nat.card G := by
  by_cases hx : Nonempty (Fiber (G := G) a b)
  · obtain ⟨⟨q,hq⟩⟩ := hx
    exact (Nat.mul_le_mul_right _ bound).trans_eq (exact_fiber_count a b q hq)
  · haveI : IsEmpty (Fiber (G := G) a b) := not_nonempty_iff.mp hx
    simp

section Cyclic

variable {Q : Type*} [Group Q]

def cyclicConj (t : Q) : MulAction (Subgroup.zpowers t) Q where
  smul g x := (g : Q) * x * (g : Q)⁻¹
  one_smul x := by change (1 : Q)*x*(1:Q)⁻¹ = x; simp
  mul_smul a b x := by
    change (((a*b : Subgroup.zpowers t) : Q)*x*((a*b : Subgroup.zpowers t) : Q)⁻¹) =
      (a : Q)*((b : Q)*x*(b : Q)⁻¹)*(a : Q)⁻¹
    simp only [Subgroup.coe_mul]
    group

/-- If a finite reduction ensures a lower bound on the T-conjugacy orbit
of b, the same bound divides the number of possible exponents. The
arithmetic exponent parametrization is an equivalence with the cyclic
subgroup and can be supplied at its exact order. -/
theorem finite_cyclic_collision [Finite Q] (t a b : Q) (N K : ℕ)
    (powers : Fin N ≃ Subgroup.zpowers t)
    (rot : ∀ i : Fin N, ((powers i : Subgroup.zpowers t) : Q) = t^i.val)
    (bound : letI := cyclicConj t; K ≤ Nat.card (MulAction.orbit (Subgroup.zpowers t) b)) :
    K * Nat.card {i : Fin N // t^i.val*a*(t^i.val)⁻¹ = b} ≤ N := by
  letI := cyclicConj t
  let S := {i : Fin N // t^i.val*a*(t^i.val)⁻¹ = b}
  let E : S ≃ Fiber (G := Subgroup.zpowers t) a b :=
    { toFun := fun i => ⟨powers i.val, by
        change ((powers i.val : Subgroup.zpowers t) : Q)*a*((powers i.val : Subgroup.zpowers t) : Q)⁻¹ = b
        rw [rot]
        exact i.property⟩
      invFun := fun x => ⟨powers.symm x.val, by
        have h : (((x.val : Subgroup.zpowers t) : Q)*a*((x.val : Subgroup.zpowers t) : Q)⁻¹) = b := x.property
        have e := rot (powers.symm x.val)
        rw [powers.apply_symm_apply] at e
        rw [← e]
        exact h⟩
      left_inv := fun i => Subtype.ext (powers.symm_apply_apply _)
      right_inv := fun i => Subtype.ext (powers.apply_symm_apply _) }
  change K * Nat.card S ≤ N
  have hc : Nat.card (Fin N) = N := by simp [Nat.card_eq_fintype_card]
  rw [Nat.card_congr E, ← hc, Nat.card_congr powers]
  exact fiber_times_orbit_bound a b K bound

end Cyclic
end RecurrenceFormal.CollisionFiber

#print axioms RecurrenceFormal.CollisionFiber.exact_fiber_count
#print axioms RecurrenceFormal.CollisionFiber.finite_cyclic_collision
