import Portal
import DonorOrbit
import Mathlib.GroupTheory.Perm.Fin

/-! The finite routing word is turned into an actual cyclic sheet schedule.
An appended nonempty identity block reserves a sheet after all visits. -/
namespace RecurrenceFormal.CyclicSchedule

open Equiv Portal

variable {E : Type*} [Finite E]

theorem rotate_trans (n : ℕ) (i j : Fin (n + 1)) :
    (finRotate (n + 1)).SameCycle i j := by
  cases n with
  | zero =>
    have hij : i = j := Fin.ext (by
      have hi := i.isLt
      have hj := j.isLt
      omega)
    exact hij.sameCycle _
  | succ n =>
    apply isCycle_finRotate.sameCycle
    · have hi : i ∈ (finRotate (n + 2)).support := by rw [support_finRotate]; simp
      exact Perm.mem_support.mp hi
    · have hj : j ∈ (finRotate (n + 2)).support := by rw [support_finRotate]; simp
      exact Perm.mem_support.mp hj

theorem word_prefix {G : Type*} [Group G] (n : ℕ) (w : List G)
    (hlen : w.length = n + 1) (hval : evaluate w = 1)
    (s : Fin (n + 1)) :
    evaluate (w.take (finRotate (n + 1) s).val) =
      w[s.val]'(hlen.symm ▸ s.isLt) * evaluate (w.take s.val) := by
  have hsel : s.val < w.length := hlen.symm ▸ s.isLt
  have hnext := congrArg evaluate (List.take_succ_eq_append_getElem hsel)
  rw [evaluate_append, evaluate_singleton] at hnext
  by_cases hs : s = Fin.last n
  · rw [hs, coe_finRotate, if_pos rfl]
    simp only [List.take_zero, evaluate_nil]
    have hlen' : s.val + 1 = w.length := by rw [hs, Fin.val_last, hlen]
    rw [hlen', List.take_length, hval] at hnext
    simpa only [hs] using hnext
  · rw [coe_finRotate_of_ne_last hs]
    exact hnext

/-- The portal return must have transitive allowed moves. The conclusion
actually supplies prefix states and their wrap-around equation, rather
than assuming them. Sheet zero is not used as a visit. -/
theorem exists_cyclic_schedule (a : Perm E) (U : Subgroup (Perm E)) (z : E)
    (hTrans : ∀ x y : E, ∃ g ∈ Subgroup.closure (moves a U), g x = y) :
    ∃ n : ℕ, ∃ g h : Fin (n + 1) → Perm E, ∃ pick : E → Fin (n + 1),
      (∀ s, h s ∈ U) ∧ (∀ s, g (finRotate (n + 1) s) = a * h s * g s) ∧
      (∀ e, g (pick e) e = z) ∧ (∀ e, pick e ≠ 0) ∧ g 0 = 1 := by
  classical
  letI := Fintype.ofFinite E
  let xs := (Finset.univ : Finset E).toList
  obtain ⟨w, u, hvisit, hu, htotal⟩ :=
    return_identity_after_visiting a U (fun x y => hTrans x y) z xs
  obtain ⟨pad, hpn, hpl, hpv⟩ := nonempty_idle a U
  let v := (w ++ u) ++ pad
  have hp : 0 < pad.length := List.length_pos_iff.mpr hpn
  have hvp : 0 < v.length := by
    dsimp [v]
    simp only [List.length_append]
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hvp)
  have hv : evaluate v = 1 := by dsimp [v]; rw [evaluate_append, htotal, hpv, mul_one]
  have hlegal : legal (moves a U) v := legal_append (legal_append (visits_legal hvisit) hu) hpl
  let g : Fin (n + 1) → Perm E := fun s => evaluate (v.take s.val)
  have hl : ∀ s : Fin (n + 1), s.val < v.length := fun s => hn.symm ▸ s.isLt
  let h : Fin (n + 1) → Perm E := fun s => a⁻¹ * v[s.val]'(hl s)
  have hu' : ∀ s, h s ∈ U := by
    intro s
    have hv' := hlegal _ (List.getElem_mem (hl s))
    obtain ⟨u, hu, he⟩ := hv'
    simpa [h, he, ← mul_assoc] using hu
  have hpref : ∀ s, g (finRotate (n + 1) s) = a * h s * g s := by
    intro s
    simpa [g, h, ← mul_assoc] using word_prefix n v hn hv s
  have picks : ∀ e : E, ∃ s : Fin (n + 1), g s e = z ∧ s ≠ 0 := by
    intro e
    have hel : e ∈ xs := by simp [xs]
    obtain ⟨pre, rem, hpre, hcat, heval⟩ := visits_prefix hvisit e hel
    have hle : pre.length ≤ w.length := by rw [hcat, List.length_append]; omega
    have hlt : pre.length < n + 1 := by
      change pre.length < n.succ
      rw [← hn]
      dsimp [v]
      simp only [List.length_append]
      omega
    refine ⟨⟨pre.length, hlt⟩, ?_, ?_⟩
    · change (evaluate (v.take pre.length)) e = z
      have hv' : v = pre ++ (rem ++ u ++ pad) := by simp [v, hcat, List.append_assoc]
      rw [hv', List.take_left]
      simpa [Equiv.Perm.smul_def] using heval
    · intro hzero
      have hz : pre.length = 0 := congrArg Fin.val hzero
      exact hpre (List.length_eq_zero_iff.mp hz)
  choose pick hpick hnon using picks
  exact ⟨n, g, h, pick, hu', hpref, hpick, hnon, rfl⟩

/-- End-to-end finite permutation part: allowed transitive return
moves, and an actual realization of the local donor dynamics, give one
distinguished cycle while preserving the original unmarked arrows on
reserved sheet zero. Realizing the dynamics within the group action
with all its marked relators is the geometric input, not this theorem. -/
theorem sew_given_dynamics {M : Set E} (p : Perm E) (U : Subgroup (Perm M)) (z : M)
    (hTrans : ∀ x y : M,
      ∃ g ∈ Subgroup.closure (moves (ReturnMap.ofSection p M) U), g x = y)
    (hcover : ∀ x, ∃ a : M, p.SameCycle x a.val)
    (hrealize : ∀ (n : ℕ) (h : Fin (n + 1) → Perm M), (∀ s, h s ∈ U) →
      ∃ q : Perm (E × Fin (n + 1)), DonorOrbit.Dynamics p (finRotate (n + 1)) q h) :
    ∃ (n : ℕ) (Q : Perm (E × Fin (n + 1))),
      (∀ x y, Q.SameCycle x y) ∧
      ∀ x ∉ M, Q (x, 0) = (p x, 0) := by
  obtain ⟨n, g, h, pick, hU, hpref, hvisit, hnon, _⟩ :=
    exists_cyclic_schedule (ReturnMap.ofSection p M) U z hTrans
  obtain ⟨q, D⟩ := hrealize n h hU
  obtain ⟨Q, hcycle, hfix⟩ :=
    DonorOrbit.finish_rotation D g hpref (rotate_trans n) hcover z pick hvisit
  refine ⟨n, Q, hcycle, ?_⟩
  intro x hx
  have hzero : (x, (0 : Fin (n + 1))) ∉ Set.range (fun a => (z.val, pick a)) := by
    rintro ⟨a, ha⟩
    exact hnon a (congrArg Prod.snd ha)
  exact (hfix _ hzero).trans (D.unchanged _ hx _)

end RecurrenceFormal.CyclicSchedule

#print axioms RecurrenceFormal.CyclicSchedule.rotate_trans
#print axioms RecurrenceFormal.CyclicSchedule.exists_cyclic_schedule
#print axioms RecurrenceFormal.CyclicSchedule.sew_given_dynamics
