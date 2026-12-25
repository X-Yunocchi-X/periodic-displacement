import Mathlib.Tactic

/-! Numerical portion of NC01. Link-shape counts and ordinary disk incidence
are stated as mathematical hypotheses, not asserted for an unformalized space. -/
namespace RecurrenceFormal.Curvature

def angleUnits (positive negative rungs : Nat) : Nat :=
  8 * positive + 6 * negative + 6 * rungs

theorem face_angle : angleUnits 1 1 1 = 20 := by decide
theorem flat_angle : angleUnits 3 1 2 = 42 := by decide

/-- For two rungs each negative stride k needs k positive unit strides. -/
theorem two_rung_link_shape (k b : Nat) (hk : 3 ≤ k) (hb : 1 ≤ b) :
    6 ≤ k*b+b+2 ∧
    (k*b+b+2 = 6 → k=3 ∧ b=1) ∧
    (4 ≤ k → 7 ≤ k*b+b+2) := by
  have hmul : k ≤ k*b := by nlinarith
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    have hk' : k = 3 := by omega
    have hb' : b = 1 := by omega
    exact ⟨hk', hb'⟩
  · intro hk4
    omega

theorem many_rungs_link_shape (positive negative rungs : Nat)
    (hr : 4 ≤ rungs) (hRails : rungs ≤ positive + negative) :
    8 ≤ positive + negative + rungs := by omega

theorem interior_angle_bound (positive negative rungs : Nat)
    (h : positive+negative+rungs ≥ 7 ∨
      (positive = 3 ∧ negative = 1 ∧ rungs = 2)) :
    42 ≤ angleUnits positive negative rungs := by
  unfold angleUnits
  rcases h with h | ⟨a,b,c⟩
  · omega
  · omega

/-- Euler's formula and incidence force the usual face count for a simple
triangular disk. Here n is both the perimeter edge and boundary vertex count. -/
theorem triangle_disk_face_count (I n E F : Nat)
    (euler : I+n+F = E+1) (incidence : 3*F+n = 2*E) :
    F+2 = 2*I+n := by omega

/-- The total angles and two disk incidence identities imply the stated
linear area bound; the sharper additive constant is also recorded. -/
theorem linear_area_from_angles (I n E F inside boundary : Nat)
    (euler : I+n+F = E+1) (incidence : 3*F+n = 2*E)
    (total : inside+boundary=20*F) (interior : 42*I ≤ inside) :
    F ≤ 21*n ∧ F+42 ≤ 21*n := by
  have h := triangle_disk_face_count I n E F euler incidence
  omega

end RecurrenceFormal.Curvature

#print axioms RecurrenceFormal.Curvature.two_rung_link_shape
#print axioms RecurrenceFormal.Curvature.linear_area_from_angles

