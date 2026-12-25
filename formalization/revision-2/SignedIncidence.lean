import SignedSewing

/-! AC06's indexed incidence check expressed entirely in the original signed
permutation action. This layer derives each of the six endpoint fits from
marked-arrow data; it does not start from a property of the new action. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {X G : Type*} {m : Marking G X} {w : Nat → Letter G} {n : Nat}

theorem positive_source (p : G → Perm X) {i : Nat} {g : G} (e : w i = .pos g)
    (x : X) : sourceAt p w i x = runPrefix p w i x := by
  simp [sourceAt, arrowSource, e]

theorem positive_target (p : G → Perm X) {i : Nat} {g : G} (e : w i = .pos g)
    (x : X) : p g (sourceAt p w i x) = runPrefix p w (i+1) x := by
  simp [positive_source p e, runPrefix, e, signed, Perm.mul_apply]

theorem negative_source (p : G → Perm X) {i : Nat} {g : G} (e : w i = .neg g)
    (x : X) : sourceAt p w i x = runPrefix p w (i+1) x := by
  simp [sourceAt, arrowSource, runPrefix, signed, e, Perm.mul_apply]
  rfl

theorem negative_target (p : G → Perm X) {i : Nat} {g : G} (e : w i = .neg g)
    (x : X) : p g (sourceAt p w i x) = runPrefix p w i x := by
  simp [sourceAt, arrowSource, e]

theorem Chart.transport_high (c : Chart m w n) {i : Nat} {x : X} (h : x ∈ c.high i) :
    c.transport i x = c.matched i x := by
  classical
  simp [Chart.transport, h]

theorem Chart.transport_low (c : Chart m w n) {i : Nat} {x : X} (h : x ∉ c.high i) :
    c.transport i x = x := by
  classical
  simp [Chart.transport, h]

/-- An original slot either stays within a single matched arc (plain), or
uses a marked arrow and matches its high endpoint at the same signed slot.
The conditions concern only the old marks and the old matched cell IDs. -/
inductive ValidSlot (c : Chart m w n) (i : Nat) (x : X) : Prop
  | plain
      (hSame : c.transport i x = c.transport (i+1) x)
      (ha : sourceAt m.original w i (c.transport i x) ∉ m.highTarget (w i).generator)
      (hb : sourceAt m.original w i (c.transport i x) ∉ m.highSource (w i).generator) :
      ValidSlot c i x
  | targetPos (g : G) (e : w i = .pos g)
      (hlo : x ∉ c.high i) (hhi : x ∈ c.high (i+1))
      (hmark : sourceAt m.original w i x ∈ m.highTarget g)
      (hmatch : sourceAt m.original w i (c.matched (i+1) x) =
        m.matching g (sourceAt m.original w i x)) : ValidSlot c i x
  | targetNeg (g : G) (e : w i = .neg g)
      (hhi : x ∈ c.high i) (hlo : x ∉ c.high (i+1))
      (hmark : sourceAt m.original w i x ∈ m.highTarget g)
      (hmatch : sourceAt m.original w i (c.matched i x) =
        m.matching g (sourceAt m.original w i x)) : ValidSlot c i x
  | sourcePos (g : G) (e : w i = .pos g)
      (hhi : x ∈ c.high i) (hlo : x ∉ c.high (i+1))
      (hmark : sourceAt m.original w i x ∈ m.highSource g)
      (hmatch : sourceAt m.original w i (c.matched i x) =
        m.matching g (sourceAt m.original w i x)) : ValidSlot c i x
  | sourceNeg (g : G) (e : w i = .neg g)
      (hlo : x ∉ c.high i) (hhi : x ∈ c.high (i+1))
      (hmark : sourceAt m.original w i x ∈ m.highSource g)
      (hmatch : sourceAt m.original w i (c.matched (i+1) x) =
        m.matching g (sourceAt m.original w i x)) : ValidSlot c i x

theorem ValidSlot.fits {c : Chart m w n} {i : Nat} {x : X} (h : ValidSlot c i x) :
    Fits m (w i) (runPrefix m.original w i (c.transport i x))
      (runPrefix m.original w (i+1) (c.transport (i+1) x)) := by
  cases h with
  | plain hSame ha hb =>
      rw [← hSame]
      cases e : w i with
      | pos g =>
        have ha' : sourceAt m.original w i (c.transport i x) ∉ m.highTarget g := by simpa only [e, Letter.generator] using ha
        have hb' : sourceAt m.original w i (c.transport i x) ∉ m.highSource g := by simpa only [e, Letter.generator] using hb
        rw [← positive_source m.original e, ← positive_target m.original e]
        exact Fits.unmarkedPos g _ ha' hb'
      | neg g =>
        have ha' : sourceAt m.original w i (c.transport i x) ∉ m.highTarget g := by simpa only [e, Letter.generator] using ha
        have hb' : sourceAt m.original w i (c.transport i x) ∉ m.highSource g := by simpa only [e, Letter.generator] using hb
        rw [← negative_target m.original e, ← negative_source m.original e]
        exact Fits.unmarkedNeg g _ ha' hb'
  | targetPos g e hlo hhi hm hmatch =>
      rw [c.transport_low hlo, c.transport_high hhi,
        ← positive_source m.original e, ← positive_target m.original e, hmatch, e]
      exact Fits.targetPos g _ hm
  | targetNeg g e hhi hlo hm hmatch =>
      rw [c.transport_high hhi, c.transport_low hlo,
        ← negative_target m.original e, ← negative_source m.original e, hmatch, e]
      exact Fits.targetNeg g _ hm
  | sourcePos g e hhi hlo hm hmatch =>
      rw [c.transport_high hhi, c.transport_low hlo,
        ← positive_source m.original e, ← positive_target m.original e, hmatch, e]
      exact Fits.sourcePos g _ hm
  | sourceNeg g e hlo hhi hm hmatch =>
      rw [c.transport_low hlo, c.transport_high hhi,
        ← negative_target m.original e, ← negative_source m.original e, hmatch, e]
      exact Fits.sourceNeg g _ hm

theorem signed_relator_of_incidence [Finite X] (c : Chart m w n)
    (hold : runPrefix m.original w n = 1)
    (hslots : ∀ i < n, ∀ x, ValidSlot c i x) : runPrefix m.update w n = 1 :=
  signed_relator c hold (fun i hi x => (hslots i hi x).fits)

noncomputable def action_of_incidence {D : Type*} [Finite X] (m : Marking G X)
    (w : D → Nat → Letter G) (n : D → Nat) (c : ∀ d, Chart m (w d) (n d))
    (hold : ∀ d, runPrefix m.original (w d) (n d) = 1)
    (hslots : ∀ d, ∀ i < n d, ∀ x, ValidSlot (c d) i x) :
    PresentedGroup (Set.range (fun d => freeWord (w d) (n d))) →* Perm X :=
  rewiredRepresentation m w n c hold (fun d i hi x => (hslots d i hi x).fits)

/-- Signed occurrence source is itself an equivalence in the cell start. -/
def sourceAtEquiv (p : G → Perm X) (w : Nat → Letter G) (i : Nat) : Perm X :=
  (runPrefix p w i).trans (match w i with
    | .pos _ => Equiv.refl X
    | .neg g => (p g).symm)

theorem sourceAtEquiv_apply (p : G → Perm X) (w : Nat → Letter G) (i : Nat) (x : X) :
    sourceAtEquiv p w i x = sourceAt p w i x := by
  simp only [sourceAtEquiv, sourceAt, Equiv.trans_apply]
  cases w i <;> rfl

/-- The matched cell at a high corner is computed by taking the exact physical
entry arrow at the old cell, changing its marked source to its matched source,
then inverting the *original* permutation runPrefix of that indexed slot. -/
def matchedCell (m : Marking G X) (w : Nat → Letter G) (j : Nat) (x : X) : X :=
  (sourceAtEquiv m.original w j).symm
    (m.matching (w j).generator (sourceAt m.original w j x))

theorem sourceAt_matchedCell (m : Marking G X) (w : Nat → Letter G) (j : Nat) (x : X) :
    sourceAt m.original w j (matchedCell m w j x) =
      m.matching (w j).generator (sourceAt m.original w j x) := by
  rw [← sourceAtEquiv_apply]
  exact Equiv.apply_symm_apply _ _

/-- Turn computed entry-slot data into a full chart transport. Entry-slot
stability and preservation of high corners express high-arc compatibility.
They are checks in the old graph and not relators of the new action. -/
def Chart.fromEntry (m : Marking G X) (w : Nat → Letter G) (n : Nat)
    (H : Nat → Set X) (j : Nat → X → Nat)
    (hH : ∀ i x, x ∈ H i → matchedCell m w (j i x) x ∈ H i)
    (hJ : ∀ i x, x ∈ H i → j i (matchedCell m w (j i x) x) = j i x)
    (hCloseH : H n = H 0)
    (hCloseJ : ∀ x, x ∈ H 0 → j n x = j 0 x) : Chart m w n where
  high := H
  matched i x := matchedCell m w (j i x) x
  entry := j
  staysHigh := hH
  entryPres := hJ
  entryArrow i x _ := sourceAt_matchedCell m w (j i x) x
  closedHigh := hCloseH
  closedMatch x hx := by rw [hCloseJ x hx]

/-- Preserving any old finite path which uses no marked arrow, with either
traversal direction. This does not require the path to be a relator. -/
theorem preserves_unmarked_trace (m : Marking G X) (w : Nat → Letter G) (n : Nat) (x : X)
    (h : ∀ i < n,
      sourceAt m.original w i x ∉ m.highTarget (w i).generator ∧
      sourceAt m.original w i x ∉ m.highSource (w i).generator) :
    runPrefix m.update w n x = runPrefix m.original w n x := by
  induction n with
  | zero => rfl
  | succ i ih =>
      have hs := h i (by omega)
      simp only [runPrefix, Perm.mul_apply]
      rw [ih (fun j hj => h j (by omega))]
      cases e : w i with
      | pos g =>
        have ha : runPrefix m.original w i x ∉ m.highTarget g := by
          simpa only [positive_source m.original e, e, Letter.generator] using hs.1
        have hb : runPrefix m.original w i x ∉ m.highSource g := by
          simpa only [positive_source m.original e, e, Letter.generator] using hs.2
        exact m.fix_unmarked g _ ha hb
      | neg g =>
        have ha : sourceAt m.original w i x ∉ m.highTarget g := by
          simpa only [e, Letter.generator] using hs.1
        have hb : sourceAt m.original w i x ∉ m.highSource g := by
          simpa only [e, Letter.generator] using hs.2
        change (m.update g).symm (runPrefix m.original w i x) =
          (m.original g).symm (runPrefix m.original w i x)
        have he : sourceAt m.original w i x = (m.original g).symm (runPrefix m.original w i x) := by
          simp [sourceAt, arrowSource, e]
        rw [← he, ← negative_target m.original e x]
        exact (Equiv.symm_apply_eq (m.update g)).mpr (m.fix_unmarked g _ ha hb).symm

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.signed_relator_of_incidence
#print axioms RecurrenceFormal.SignedSewing.action_of_incidence
#print axioms RecurrenceFormal.SignedSewing.sourceAt_matchedCell
#print axioms RecurrenceFormal.SignedSewing.preserves_unmarked_trace
