import RawOccurrence

/-! A clean donor's old finite table and allowed old arc permutations lift
automatically to every cyclic sheet schedule. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {G D X S : Type*}

def localMarking (p : G → Perm X) (a b : G → Set X) (j : G → Perm X)
    (hA : ∀ g, Preserves (j g) (a g)) (hB : ∀ g, Preserves (j g) (b g))
    (hSep : ∀ g x, x ∈ a g → x ∉ b g) : Marking G X :=
  ⟨p,j,a,b,hA,hB,hSep⟩

theorem diagonal_sourceAt (p : G → Perm X) (w : Nat → Letter G) (i : Nat)
    (x : X) (s : S) :
    sourceAt (fun g => (p g).prodCongr (Equiv.refl S)) w i (x,s) =
      (sourceAt p w i x, s) := by
  simp only [sourceAt, diagonal_runPrefix]
  cases e : w i <;> rfl

variable (p : G → Perm X) (a b : G → Set X) (j : G → S → Perm X) (t : Perm S)
variable (jA : ∀ g s, Preserves (j g s) (a g))
variable (jB : ∀ g s, Preserves (j g s) (b g))
variable (sep : ∀ g x, x ∈ a g → x ∉ b g)

abbrev localAt (s : S) : Marking G X :=
  localMarking p a b (fun g => j g s) (fun g => jA g s) (fun g => jB g s) sep

theorem matchedCell_sheet (w : Nat → Letter G) (i : Nat) (x : X) (s : S) :
    matchedCell (sheetMarking p a b j t jA jB sep) w i (x,s) =
      (matchedCell (localAt p a b j jA jB sep s) w i x, t s) := by
  apply sourceAt_injective (sheetMarking p a b j t jA jB sep).original w i
  rw [sourceAt_matchedCell]
  change (sheetMarking p a b j t jA jB sep).matching (w i).generator
      (sourceAt (fun g => (p g).prodCongr (Equiv.refl S)) w i (x,s)) =
    sourceAt (fun g => (p g).prodCongr (Equiv.refl S)) w i
      (matchedCell (localAt p a b j jA jB sep s) w i x, t s)
  rw [diagonal_sourceAt, diagonal_sourceAt]
  change (j (w i).generator s (sourceAt p w i x), t s) =
    (sourceAt (localAt p a b j jA jB sep s).original w i
        (matchedCell (localAt p a b j jA jB sep s) w i x), t s)
  rw [sourceAt_matchedCell]
  rfl

theorem RawSlot.diagonal {w : Nat → Letter G} {i : Nat} {x : X} {l r : Option Nat}
    (s : S) (h : RawSlot p a b w i x l r) :
    let m := sheetMarking p a b j t jA jB sep
    RawSlot m.original m.highTarget m.highSource w i (x,s) l r := by
  let m := sheetMarking p a b j t jA jB sep
  have hA (g : G) : sourceAt m.original w i (x,s) ∈ m.highTarget g ↔
      sourceAt p w i x ∈ a g := by
    change (sourceAt (fun g => (p g).prodCongr (Equiv.refl S)) w i (x,s)).1 ∈ a g ↔ _
    rw [diagonal_sourceAt]
  have hB (g : G) : sourceAt m.original w i (x,s) ∈ m.highSource g ↔
      sourceAt p w i x ∈ b g := by
    change (sourceAt (fun g => (p g).prodCongr (Equiv.refl S)) w i (x,s)).1 ∈ b g ↔ _
    rw [diagonal_sourceAt]
  cases h with
  | plain i h => exact RawSlot.plain _ ⟨fun hh => h.1 ((hA _).mp hh), fun hh => h.2 ((hB _).mp hh)⟩
  | targetEnter g e hg => exact RawSlot.targetEnter g e ((hA g).mpr hg)
  | targetExit pos g e hg => exact RawSlot.targetExit pos g e ((hA g).mpr hg)
  | sourceEnter g e hg => exact RawSlot.sourceEnter g e ((hB g).mpr hg)
  | sourceExit pos g e hg => exact RawSlot.sourceExit pos g e ((hB g).mpr hg)

def RawTable.diagonal {w : Nat → Letter G} {n : Nat} (T : RawTable p a b w n) :
    let m := sheetMarking p a b j t jA jB sep
    RawTable m.original m.highTarget m.highSource w n where
  entry i y := T.entry i y.1
  periodic y := T.periodic y.1
  slot i hi y := RawSlot.diagonal p a b j t jA jB sep y.2 (T.slot i hi y.1)

theorem RawTable.diagonal_compatible {w : Nat → Letter G} {n : Nat} (T : RawTable p a b w n)
    (h : ∀ s, CompatibleTable (localAt p a b j jA jB sep s) w n T) :
    CompatibleTable (sheetMarking p a b j t jA jB sep) w n (T.diagonal p a b j t jA jB sep) where
  highArc i y e he := by
    rcases y with ⟨x,s⟩
    change T.entry i (matchedCell (sheetMarking p a b j t jA jB sep) w e (x,s)).1 = some e
    rw [matchedCell_sheet]
    exact (h s).highArc i x e he
  exitArrow i hi y e he hnone := by
    rcases y with ⟨x,s⟩
    rw [matchedCell_sheet]
    change sourceAt (fun g => (p g).prodCongr (Equiv.refl S)) w i
      (matchedCell (localAt p a b j jA jB sep s) w e x, t s) =
      (sheetMarking p a b j t jA jB sep).matching (w i).generator
        (sourceAt (fun g => (p g).prodCongr (Equiv.refl S)) w i (x,s))
    rw [diagonal_sourceAt, diagonal_sourceAt]
    change (sourceAt (localAt p a b j jA jB sep s).original w i
        (matchedCell (localAt p a b j jA jB sep s) w e x), t s) =
      ((localAt p a b j jA jB sep s).matching (w i).generator
        (sourceAt (localAt p a b j jA jB sep s).original w i x), t s)
    rw [(h s).exitArrow i hi x e he hnone]

/-- For any assignment of compatible old donor matchings, copying onto
sheets and advancing on a crossing supplies actual signed incidence. -/
theorem sheet_incidence_of_clean_tables (w : D → Nat → Letter G) (n : D → Nat)
    (T : ∀ d, RawTable p a b (w d) (n d))
    (h : ∀ s d, CompatibleTable (localAt p a b j jA jB sep s) (w d) (n d) (T d)) :
    Incidence (sheetMarking p a b j t jA jB sep) w n :=
  incidence_of_raw_tables _ w n
    (fun d => (T d).diagonal p a b j t jA jB sep)
    (fun d => (T d).diagonal_compatible p a b j t jA jB sep (fun s => h s d))

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.sheet_incidence_of_clean_tables
