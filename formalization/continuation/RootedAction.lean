import Presentation
import Chart

/-! Exact bridge from the abstract rooted action in the finite-source theorem
to the positive recurrence: no extra chart equations are assumed on phases. -/
namespace RecurrenceFormal.Presentation

open Equiv

variable {X : Type*} [Fintype X]

noncomputable def cycleEnumeration (t : Perm X) (o : X)
    (hc : t.IsCycleOn (Set.univ : Set X)) : Fin (Fintype.card X) ≃ X := by
  have hc' : t.IsCycleOn (↑(Finset.univ : Finset X) : Set X) := by simpa only [Finset.coe_univ] using hc
  refine Equiv.ofBijective (fun i => (t ^ i.val) o) ⟨?_, ?_⟩
  · intro i j h
    have h' := (hc'.pow_apply_eq_pow_apply
      (s := (Finset.univ : Finset X)) (Finset.mem_univ o)).mp h
    rw [Finset.card_univ] at h'
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'
  · intro x
    obtain ⟨n, hn, he⟩ := hc'.exists_pow_eq
      (s := (Finset.univ : Finset X)) (Finset.mem_univ o) (Finset.mem_univ x)
    exact ⟨⟨n, by simpa only [Finset.card_univ] using hn⟩, he⟩

theorem cycleEnumeration_apply (t : Perm X) (o : X)
    (hc : t.IsCycleOn (Set.univ : Set X)) (i : Fin (Fintype.card X)) :
    cycleEnumeration t o hc i = (t ^ i.val) o := rfl

theorem cycleEnumeration_root (t : Perm X) (o : X) (hc : t.IsCycleOn (Set.univ : Set X))
    (hp : 0 < Fintype.card X) :
    cycleEnumeration t o hc (Chart.root hp) = o := by
  rw [cycleEnumeration_apply]
  simp [Chart.root]

theorem cycleEnumeration_shift (t : Perm X) (o : X) (hc : t.IsCycleOn (Set.univ : Set X))
    (hp : 0 < Fintype.card X) (d : ℕ) (i : Fin (Fintype.card X)) :
    cycleEnumeration t o hc (shift hp d i) = (t ^ d) (cycleEnumeration t o hc i) := by
  have hc' : t.IsCycleOn (↑(Finset.univ : Finset X) : Set X) := by simpa only [Finset.coe_univ] using hc
  rw [cycleEnumeration_apply, cycleEnumeration_apply, ← Perm.mul_apply, ← pow_add]
  apply (hc'.pow_apply_eq_pow_apply
    (s := (Finset.univ : Finset X)) (Finset.mem_univ o)).mpr
  change ((i.val+d) % Fintype.card X) % (Finset.univ : Finset X).card =
    (d+i.val) % (Finset.univ : Finset X).card
  simp [Nat.add_comm]

/-- The positive lift of any actual finite Γ_k-action with one T-cycle and an
L_k-fixed root. The pointwise separation F(o) ≠ T^(k+1)(o) suffices to make the
lift a nontranslation and follows from the paper's protected finite graph. -/
theorem positive_periodic_from_rooted_action {k : ℕ}
    (ρ : Gamma k →* Perm X) (o : X)
    (hc : (ρ (T k)).IsCycleOn (Set.univ : Set X))
    (hfixed : ∀ g ∈ L k, ρ g o = o)
    (hsep : ρ (F k) o ≠ (ρ (T k) ^ (k+1)) o) :
    ∃ f : Nat → Nat,
      (∀ n, 1 ≤ n → 0 < f n ∧ f (f n) = f (n+1)+k ∧
        f (n+Fintype.card X) = f n+Fintype.card X) ∧
      ∃ n, 1 ≤ n ∧ f n ≠ n+(k+1) := by
  haveI : Nonempty X := ⟨o⟩
  let p := Fintype.card X
  have hp : 0 < p := Fintype.card_pos
  let t := ρ (T k)
  let v := ρ (F k)
  let e : Fin p ≃ X := cycleEnumeration t o hc
  let V : Fin p → Fin p := fun i => e.symm (v (e i))
  let Pn : Fin (k+1) → Fin p := fun j => e.symm (ρ (P k j) o)
  have hv (i : Fin p) : e (V i) = v (e i) := e.apply_symm_apply _
  have hpn (j : Fin (k+1)) : e (Pn j) = ρ (P k j) o := e.apply_symm_apply _
  have htp (d : ℕ) (i : Fin p) : e (shift hp d i) = (t ^ d) (e i) :=
    cycleEnumeration_shift t o hc hp d i
  have he0 : e (Chart.root hp) = o := cycleEnumeration_root t o hc hp
  have habs : ∀ j, v (ρ (P k j) o) = ρ (Q k j) o := (fixes_L_iff ρ o).mp hfixed
  have hP (j : Fin (k+1)) : ρ (P k j) o = (t ^ (k*(j.val+1))) (v o) := by
    simp only [P, map_mul, map_pow, Perm.mul_apply, t, v]
  have hQ0 : ρ (Q k (0 : Fin (k+1))) o = (t ^ (k*(k+2))) (v o) := by
    simp [Q, t, v, Perm.mul_apply]
  have hQ (j : Fin k) : ρ (Q k j.succ) o = (t ^ j.val) o := by
    simp [Q, t]
  have relV (x : X) : v (v x) = (t ^ k) (v (t x)) := by
    have h := congrArg (fun g => ρ g x) (relation k)
    simpa only [map_mul, map_pow, pow_two, Perm.mul_apply, t, v] using h
  apply Chart.positive_periodic_from_chart hp V Pn
  · exact e.symm.injective.comp (v.injective.comp e.injective)
  · intro i
    apply e.injective
    rw [hv, hv, htp, hv, htp, pow_one]
    exact relV (e i)
  · apply e.injective
    rw [hpn, hP, htp, hv, he0, Fin.val_zero]
    simp
  · intro j
    apply e.injective
    rw [hpn, hP, htp, hpn, hP]
    have h : k*(j.succ.val+1) = k + k*(j.castSucc.val+1) := by
      change k*((j.val+1)+1) = k + k*(j.val+1)
      ring
    rw [h, pow_add, Perm.mul_apply]
  · apply e.injective
    rw [hv, hpn, habs, hQ0, htp, hpn, hP]
    have h : k*(k+2) = k + k*((Fin.last k).val+1) := by
      simp only [Fin.val_last]
      ring
    rw [h, pow_add, Perm.mul_apply]
  · intro j
    apply e.injective
    rw [hv, hpn, habs, hQ, htp, he0]
  · refine ⟨Chart.root hp, ?_⟩
    intro hh
    apply hsep
    have hh' := congrArg e hh
    simpa only [hv, htp, he0, v, t] using hh'

end RecurrenceFormal.Presentation

#print axioms RecurrenceFormal.Presentation.cycleEnumeration_shift
#print axioms RecurrenceFormal.Presentation.positive_periodic_from_rooted_action
