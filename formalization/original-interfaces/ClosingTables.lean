import ClosingFiber

/-! Closing chart after the donor switch: a protected old cell is unchanged;
inverting each actual occurrence slot rules out ghost crossings. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {G X S D : Type*}

def affected (p : G → Perm X) (A B : G → Set X) (w : Nat → Letter G) (n : Nat) (x : X) : Prop :=
  ∃ i < n, sourceAt p w i x ∈ A (w i).generator ∨ sourceAt p w i x ∈ B (w i).generator

theorem source_preserved (m : Marking G X) (w : Nat → Letter G) (n i : Nat) (hi : i < n) (x : X)
    (h : ∀ j < n, unmarked m.original m.highTarget m.highSource w j x) :
    sourceAt m.update w i x = sourceAt m.original w i x := by
  cases e : w i with
  | pos g =>
      rw [positive_source _ e, positive_source _ e]
      exact preserves_unmarked_trace m w i x (fun j hj => h j (lt_trans hj hi))
  | neg g =>
      rw [negative_source _ e, negative_source _ e]
      exact preserves_unmarked_trace m w (i+1) x (fun j hj => h j (by omega))

/-- The data is exactly the disjointness of affected cells, expressed via
their old original slot sources. The entry witness says each claimed
active high arc is genuinely based on one original marked occurrence. -/
structure ProtectedTable (p : G → Perm X) (a b A B : G → Set X)
    (w : Nat → Letter G) (n : Nat) where
  table : RawTable p A B w n
  entryMarked : ∀ i x e, table.entry i x = some e →
    e < n ∧ (sourceAt p w e x ∈ A (w e).generator ∨ sourceAt p w e x ∈ B (w e).generator)
  disjointCells : ∀ x, affected p A B w n x → ∀ i < n, unmarked p a b w i x

variable {p : G → Perm X} {a b A B : G → Set X} {w : Nat → Letter G} {n : Nat}

theorem ProtectedTable.beforeAfter (T : ProtectedTable p a b A B w n)
    (m : Marking G (X×S))
    (ho : m.original = (fun g => (p g).prodCongr (Equiv.refl S)))
    (hA : ∀ g y, y ∈ m.highTarget g ↔ y.1 ∈ a g)
    (hB : ∀ g y, y ∈ m.highSource g ↔ y.1 ∈ b g)
    (x : X) (s : S) (hx : affected p A B w n x) (i : Nat) (hi : i<n) :
    sourceAt m.update w i (x,s) = (sourceAt p w i x,s) := by
  rw [source_preserved m w n i hi (x,s)]
  · rw [ho, diagonal_sourceAt]
  · intro j hj
    have h := T.disjointCells x hx j hj
    unfold unmarked
    rw [hA, hB, ho, diagonal_sourceAt]
    exact h

/-- No actual old-arrow occurrence in the donor-switched relator falsely
acquires a protected mark: its cell start is the unique unchanged old
protected start at that same indexed slot. -/
theorem ProtectedTable.noGhost (T : ProtectedTable p a b A B w n)
    (m : Marking G (X×S))
    (ho : m.original = (fun g => (p g).prodCongr (Equiv.refl S)))
    (hA : ∀ g y, y ∈ m.highTarget g ↔ y.1 ∈ a g)
    (hB : ∀ g y, y ∈ m.highSource g ↔ y.1 ∈ b g)
    (W : Set S) (y : X×S) (i : Nat) (hi : i<n)
    (hmark : sourceAt m.update w i y ∈ marksOn A W (w i).generator ∨
      sourceAt m.update w i y ∈ marksOn B W (w i).generator) :
    affected p A B w n y.1 ∧ y.2 ∈ W := by
  let v := sourceAt m.update w i y
  let x := (sourceAtEquiv p w i).symm v.1
  have hx : sourceAt p w i x = v.1 := by
    rw [← sourceAtEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  have hm : (v.1 ∈ A (w i).generator ∨ v.1 ∈ B (w i).generator) ∧ v.2 ∈ W := by
    rcases hmark with hmark | hmark
    · exact ⟨Or.inl hmark.1,hmark.2⟩
    · exact ⟨Or.inr hmark.1,hmark.2⟩
  have hOld : affected p A B w n x := ⟨i,hi,hx.symm ▸ hm.1⟩
  have hSame : (x,v.2) = y := by
    apply sourceAt_injective m.update w i
    rw [T.beforeAfter m ho hA hB x v.2 hOld i hi, hx]
  rw [← hSame]
  exact ⟨hOld,hm.2⟩

variable (T : ProtectedTable p a b A B w n) (m : Marking G (X×S))
variable (ho : m.original = (fun g => (p g).prodCongr (Equiv.refl S)))
variable (hA : ∀ g y, y ∈ m.highTarget g ↔ y.1 ∈ a g)
variable (hB : ∀ g y, y ∈ m.highSource g ↔ y.1 ∈ b g)
variable (W : Set S)

include T ho hA hB in
theorem RawSlot.close_active {i : Nat} {x : X} {l r : Option Nat}
    (s : S) (hi : i<n) (hh : affected p A B w n x) (hs : s ∈ W)
    (h : RawSlot p A B w i x l r) :
    RawSlot m.update (marksOn A W) (marksOn B W) w i (x,s) l r := by
  have hA' (g : G) : sourceAt m.update w i (x,s) ∈ marksOn A W g ↔ sourceAt p w i x ∈ A g := by
    rw [T.beforeAfter m ho hA hB x s hh i hi]
    exact and_iff_left hs
  have hB' (g : G) : sourceAt m.update w i (x,s) ∈ marksOn B W g ↔ sourceAt p w i x ∈ B g := by
    rw [T.beforeAfter m ho hA hB x s hh i hi]
    exact and_iff_left hs
  cases h with
  | plain h hh => exact RawSlot.plain _ ⟨fun hm => hh.1 ((hA' _).mp hm), fun hm => hh.2 ((hB' _).mp hm)⟩
  | targetEnter g e h => exact RawSlot.targetEnter g e ((hA' g).mpr h)
  | targetExit j g e h => exact RawSlot.targetExit j g e ((hA' g).mpr h)
  | sourceEnter g e h => exact RawSlot.sourceEnter g e ((hB' g).mpr h)
  | sourceExit j g e h => exact RawSlot.sourceExit j g e ((hB' g).mpr h)

noncomputable def ProtectedTable.closeRaw :
    RawTable m.update (marksOn A W) (marksOn B W) w n := by
  classical
  let active : X×S → Prop := fun y => affected p A B w n y.1 ∧ y.2 ∈ W
  refine ⟨fun i y => if active y then T.table.entry i y.1 else none, ?_, ?_⟩
  · intro y
    simp only [T.table.periodic]
  · intro i hi y
    rcases y with ⟨x,s⟩
    by_cases hy : active (x,s)
    · simp only [hy, if_true]
      exact RawSlot.close_active T m ho hA hB W s hi hy.1 hy.2 (T.table.slot i hi x)
    · simp only [hy, if_false]
      exact RawSlot.plain none ⟨fun ha => hy (T.noGhost m ho hA hB W (x,s) i hi (Or.inl ha)),
        fun hb => hy (T.noGhost m ho hA hB W (x,s) i hi (Or.inr hb))⟩

theorem ProtectedTable.closeRaw_entry_on (i : Nat) (y : X×S)
    (h : affected p A B w n y.1 ∧ y.2 ∈ W) :
    (T.closeRaw m ho hA hB W).entry i y = T.table.entry i y.1 := by
  classical
  simp [ProtectedTable.closeRaw, h]

theorem ProtectedTable.closeRaw_entry_off (i : Nat) (y : X×S)
    (h : ¬(affected p A B w n y.1 ∧ y.2 ∈ W)) :
    (T.closeRaw m ho hA hB W).entry i y = none := by
  classical
  simp [ProtectedTable.closeRaw, h]

variable (σ : Perm S) (hσ : Preserves σ W) (sep : ∀ g x, x ∈ A g → x ∉ B g)

include ho hA hB in
theorem ProtectedTable.matchedCell_close (x : X) (s : S) (i e : Nat)
    (hx : affected p A B w n x) (hs : s ∈ W) (he : T.table.entry i x = some e) :
    matchedCell (closingMarking m.update A B W σ hσ sep) w e (x,s) = (x,σ s) := by
  apply sourceAt_injective m.update w e
  have hh := T.entryMarked i x e he
  change sourceAt (closingMarking m.update A B W σ hσ sep).original w e
    (matchedCell (closingMarking m.update A B W σ hσ sep) w e (x,s)) = _
  rw [sourceAt_matchedCell]
  change (closingMarking m.update A B W σ hσ sep).matching (w e).generator
    (sourceAt m.update w e (x,s)) = sourceAt m.update w e (x,σ s)
  rw [T.beforeAfter m ho hA hB x s hx e hh.1, T.beforeAfter m ho hA hB x (σ s) hx e hh.1]
  · exact closingMarking_on_mark _ _ _ _ _ _ _ _ _ _ hh.2 hs

theorem RawSlot.exit_marked {i : Nat} {x : X} {e : Nat}
    (h : RawSlot p A B w i x (some e) none) :
    sourceAt p w i x ∈ A (w i).generator ∨ sourceAt p w i x ∈ B (w i).generator := by
  cases h with
  | targetExit _ g hg h => exact Or.inl (by simpa only [hg,Letter.generator] using h)
  | sourceExit _ g hg h => exact Or.inr (by simpa only [hg,Letter.generator] using h)

theorem ProtectedTable.close_compatible :
    CompatibleTable (closingMarking m.update A B W σ hσ sep) w n (T.closeRaw m ho hA hB W) := by
  classical
  constructor
  · intro i y e he
    rcases y with ⟨x,s⟩
    have active : affected p A B w n x ∧ s ∈ W := by
      by_contra hn
      rw [T.closeRaw_entry_off m ho hA hB W i (x,s) hn] at he
      cases he
    rw [T.closeRaw_entry_on m ho hA hB W i (x,s) active] at he
    rw [T.matchedCell_close m ho hA hB W σ hσ sep x s i e active.1 active.2 he]
    rw [T.closeRaw_entry_on m ho hA hB W i (x,σ s) ⟨active.1,(hσ s).2 active.2⟩]
    exact he
  · intro i hi y e he hn
    rcases y with ⟨x,s⟩
    have active : affected p A B w n x ∧ s ∈ W := by
      by_contra hh
      rw [T.closeRaw_entry_off m ho hA hB W i (x,s) hh] at he
      cases he
    rw [T.closeRaw_entry_on m ho hA hB W i (x,s) active] at he
    rw [T.closeRaw_entry_on m ho hA hB W (i+1) (x,s) active] at hn
    have oe := T.table.slot i hi x
    rw [he,hn] at oe
    have hmark := oe.exit_marked
    rw [T.matchedCell_close m ho hA hB W σ hσ sep x s i e active.1 active.2 he]
    change sourceAt m.update w i (x,σ s) =
      (closingMarking m.update A B W σ hσ sep).matching (w i).generator (sourceAt m.update w i (x,s))
    rw [T.beforeAfter m ho hA hB x (σ s) active.1 i hi, T.beforeAfter m ho hA hB x s active.1 i hi]
    exact (closingMarking_on_mark _ _ _ _ _ _ _ _ _ _ hmark active.2).symm

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.ProtectedTable.noGhost
#print axioms RecurrenceFormal.SignedSewing.ProtectedTable.close_compatible
