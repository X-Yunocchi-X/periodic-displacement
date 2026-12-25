import SignedSheets
import CyclicSchedule

/-! The original signed incidence conditions, the finite portal schedule, and
the orbit splice now feed one presented-group action. The remaining geometric
inputs are exactly the certificates for the donor and closing incidences. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {D G X S : Type*}

def Incidence (m : Marking G X) (w : D → Nat → Letter G) (len : D → Nat) : Prop :=
  ∃ c : ∀ d, Chart m (w d) (len d), ∀ d, ∀ i < len d, ∀ x, ValidSlot (c d) i x

def Presented (w : D → Nat → Letter G) (len : D → Nat) :=
  PresentedGroup (Set.range (fun d => freeWord (w d) (len d)))

instance (w : D → Nat → Letter G) (len : D → Nat) : Group (Presented w len) :=
  inferInstanceAs (Group (PresentedGroup (Set.range fun d => freeWord (w d) (len d))))

def generator (w : D → Nat → Letter G) (len : D → Nat) (g : G) :
    Presented w len := PresentedGroup.of g

noncomputable def checkedAction [Finite X] (m : Marking G X) (w : D → Nat → Letter G)
    (len : D → Nat) (inc : Incidence m w len)
    (hrel : ∀ d, runPrefix m.original (w d) (len d) = 1) :
    Presented w len →* Perm X := by
  classical
  exact action_of_incidence m w len inc.choose hrel inc.choose_spec

@[simp] theorem checkedAction_generator [Finite X] (m : Marking G X) (w : D → Nat → Letter G)
    (len : D → Nat) (inc : Incidence m w len)
    (hrel : ∀ d, runPrefix m.original (w d) (len d) = 1) (g : G) :
    checkedAction m w len inc hrel (generator w len g) = m.update g := by
  unfold checkedAction action_of_incidence rewiredRepresentation generator
  exact PresentedGroup.toGroup.of _

theorem diagonal_runPrefix (p : G → Perm X) (w : Nat → Letter G) (n : Nat)
    (x : X) (s : S) :
    runPrefix (fun g => (p g).prodCongr (Equiv.refl S)) w n (x,s) =
      (runPrefix p w n x,s) := by
  induction n with
  | zero => rfl
  | succ i ih =>
      simp only [runPrefix, Perm.mul_apply, ih]
      cases e : w i <;> rfl

def selected {M : Set X} (root : X) (pick : M → S) : Set (X × S) :=
  Set.range (fun a => (root, pick a))

/-- The finite certificate for a complete geometric instance. Donor
automorphisms lift the prescribed portal actions. The protected packet
certifies final incidences for any rotation supported on selected copies.
All requirements are in the old action; none assumes the resulting action
exists or that its distinguished generator is one cycle. -/
structure PortalCertificates [Finite X]
    (p : G → Perm X) (w : D → Nat → Letter G) (len : D → Nat) (tg : G)
    (a b : G → Set X) (U : Subgroup (Perm (a tg))) (root : X) : Prop where
  separated : ∀ g x, x ∈ a g → x ∉ b g
  positivePortals : b tg = ∅
  donor : ∀ (n : Nat) (h : Fin (n+1) → Perm (a tg)) (pick : a tg → Fin (n+1)),
    (∀ s, h s ∈ U) → (∀ e, pick e ≠ 0) →
    ∃ (j : G → Fin (n+1) → Perm X)
      (jA : ∀ g s, Preserves (j g s) (a g))
      (jB : ∀ g s, Preserves (j g s) (b g)),
      (∀ s (e : a tg), j tg s e.val = (h s e).val) ∧
      let donor := sheetMarking p a b j (finRotate (n+1)) jA jB separated
      Incidence donor w len ∧
      ∀ R : Perm (X × Fin (n+1)), (∀ x ∉ selected root pick, R x = x) →
        ∃ close : Marking G (X × Fin (n+1)),
          close.original = donor.update ∧ close.highTarget tg = selected root pick ∧
          close.highSource tg = ∅ ∧ close.matching tg = R ∧
          (∀ g (x : X), (x,0) ∉ close.highTarget g ∧ (x,0) ∉ close.highSource g) ∧
          Incidence close w len

/-- Full finite group-action output from signed slot incidence and the portal
hypotheses. Every unmarked generator arrow is retained on sheet zero. -/
theorem sew_presented [Finite X]
    (p : G → Perm X) (w : D → Nat → Letter G) (len : D → Nat) (tg : G)
    (a b : G → Set X) (U : Subgroup (Perm (a tg))) (z : a tg) (root : X) (lag : Nat)
    (hReach : (p tg ^ lag) root = z.val)
    (hSegment : ∀ j < lag, (p tg ^ j) root ∉ a tg)
    (hold : ∀ d, runPrefix p (w d) (len d) = 1)
    (hTrans : ∀ x y : a tg, ∃ g ∈ Subgroup.closure
      (Portal.moves (ReturnMap.ofSection (p tg) (a tg)) U), g x = y)
    (hCover : ∀ x, ∃ e : a tg, (p tg).SameCycle x e.val)
    (data : PortalCertificates p w len tg a b U root) :
    ∃ (n : Nat) (rep : Presented w len →* Perm (X × Fin (n+1))),
      (∀ x y, (rep (generator w len tg)).SameCycle x y) ∧
      ∀ g x, x ∉ a g → x ∉ b g → rep (generator w len g) (x,0) = (p g x,0) := by
  obtain ⟨n, g, h, pick, hU, hpref, hvisit, hzero, _⟩ :=
    CyclicSchedule.exists_cyclic_schedule (ReturnMap.ofSection (p tg) (a tg)) U z hTrans
  obtain ⟨j, jA, jB, hj, hdonor, hclose⟩ := data.donor n h pick hU hzero
  let donor := sheetMarking p a b j (finRotate (n+1)) jA jB data.separated
  have oldDonor (d : D) : runPrefix donor.original (w d) (len d) = 1 := by
    apply Equiv.ext
    rintro ⟨x,s⟩
    change runPrefix (fun g => (p g).prodCongr (Equiv.refl (Fin (n+1))))
      (w d) (len d) (x,s) = (x,s)
    rw [diagonal_runPrefix, hold d, Perm.one_apply]
  have Dp : DonorOrbit.Dynamics (p tg) (finRotate (n+1)) (donor.update tg) h := by
    have hd := donor_dynamics p a b j (finRotate (n+1)) jA jB data.separated tg data.positivePortals
    refine ⟨hd.1, ?_⟩
    intro x s
    simpa only [hj s x] using hd.2 x.val x.property s
  obtain ⟨Q₀, hcycle, hfix⟩ := DonorOrbit.finish_rotation Dp g hpref
    (CyclicSchedule.rotate_trans n) hCover z pick hvisit
  -- The protected source is generally INSIDE a segment, not the donor
  -- portal to which the schedule routes. Shift the splice back by lag.
  let V := donor.update tg ^ lag
  have hV (s : Fin (n+1)) : V (root,s) = (z.val,s) := by
    simpa only [hReach] using DonorOrbit.walk_unchanged Dp root s lag hSegment
  let Q := V⁻¹ * Q₀ * V
  have hQcycle (x y : X × Fin (n+1)) : Q.SameCycle x y := by
    have he : Q = V⁻¹ * Q₀ * (V⁻¹)⁻¹ := by simp only [Q, inv_inv]
    rw [he, Perm.sameCycle_conj]
    exact hcycle _ _
  have hQfix (x : X × Fin (n+1)) (hx : x ∉ selected root pick) :
      Q x = donor.update tg x := by
    have hvx : V x ∉ Set.range (fun a => (z.val, pick a)) := by
      rintro ⟨e, he⟩
      apply hx
      refine ⟨e, V.injective ?_⟩
      exact (hV (pick e)).trans he
    change V⁻¹ (Q₀ (V x)) = donor.update tg x
    have hc : donor.update tg (V x) = V (donor.update tg x) :=
      congrArg (fun f : Perm (X × Fin (n+1)) => f x) (Commute.self_pow (donor.update tg) lag).eq
    rw [hfix _ hvx, hc, Perm.inv_apply_self]
  let R := (donor.update tg)⁻¹ * Q
  have hR : ∀ x ∉ selected root pick, R x = x := by
    intro x hx
    change (donor.update tg)⁻¹ (Q x) = x
    rw [hQfix x hx, Perm.inv_apply_self]
  obtain ⟨close, hco, htarget, hsource, hrot, hprotect, hinc⟩ := hclose R hR
  have hOldClose (d : D) : runPrefix close.original (w d) (len d) = 1 := by
    rw [hco]
    obtain ⟨c, hslots⟩ := hdonor
    exact signed_relator_of_incidence (c d) (oldDonor d) (hslots d)
  let rep := checkedAction close w len hinc hOldClose
  have hT : close.update tg = Q := by
    rw [rotate_is_exact_update close tg hsource (by rw [htarget, hrot]; exact hR), hco, hrot]
    change donor.update tg * ((donor.update tg)⁻¹ * Q) = Q
    group
  refine ⟨n, rep, ?_, ?_⟩
  · intro x y
    change (checkedAction close w len hinc hOldClose (generator w len tg)).SameCycle x y
    rw [checkedAction_generator, hT]
    exact hQcycle x y
  · intro f x ha hb
    change checkedAction close w len hinc hOldClose (generator w len f) (x,0) = (p f x,0)
    rw [checkedAction_generator, close.fix_unmarked f (x,0) (hprotect f x).1 (hprotect f x).2, hco]
    exact sheet_unmarked_update p a b j (finRotate (n+1)) jA jB data.separated f x 0 ha hb

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.checkedAction_generator
#print axioms RecurrenceFormal.SignedSewing.sew_presented
