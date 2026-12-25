import PoolMarking

/-! Pool any disjoint family of original affected-cell tables. Individual
matching rotations can be chosen independently and are proved compatible
with the globally pooled raw table. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {B G X : Type*} {p : G → Perm X} {a b : B → G → Set X}
variable {w : Nat → Letter G} {n : Nat}

def domainCells (k : B) : Set X := { x | affected p (a k) (b k) w n x }

def CellDisjoint (p : G → Perm X) (a b : B → G → Set X) (w : Nat → Letter G) (n : Nat) : Prop :=
  ∀ k l x, affected p (a k) (b k) w n x → affected p (a l) (b l) w n x → k = l

structure IndexedPacket (p : G → Perm X) (a b : G → Set X) (w : Nat → Letter G) (n : Nat) where
  table : RawTable p a b w n
  entryMarked : ∀ i x e, table.entry i x = some e →
    e < n ∧ (sourceAt p w e x ∈ a (w e).generator ∨ sourceAt p w e x ∈ b (w e).generator)

theorem raw_slot_in_pool (hCell : CellDisjoint p a b w n) {i : Nat} (hi : i<n)
    {x : X} {k : B} (hx : affected p (a k) (b k) w n x) {L M : Option Nat}
    (h : RawSlot p (a k) (b k) w i x L M) :
    RawSlot p (allMarks a) (allMarks b) w i x L M := by
  cases h with
  | plain e h =>
      apply RawSlot.plain
      constructor
      · rintro ⟨l,hl⟩
        have he := hCell k l x hx ⟨i,hi,Or.inl hl⟩
        subst l
        exact h.1 hl
      · rintro ⟨l,hl⟩
        have he := hCell k l x hx ⟨i,hi,Or.inr hl⟩
        subst l
        exact h.2 hl
  | targetEnter g e hm => exact RawSlot.targetEnter g e ⟨k,hm⟩
  | targetExit e g ht hm => exact RawSlot.targetExit e g ht ⟨k,hm⟩
  | sourceEnter g e hm => exact RawSlot.sourceEnter g e ⟨k,hm⟩
  | sourceExit e g ht hm => exact RawSlot.sourceExit e g ht ⟨k,hm⟩

noncomputable def poolEntry (T : ∀ k, IndexedPacket p (a k) (b k) w n)
    (i : Nat) (x : X) : Option Nat :=
  match which (fun k => @domainCells B G X p a b w n k) x with
  | none => none
  | some k => (T k).table.entry i x

theorem poolEntry_on (T : ∀ k, IndexedPacket p (a k) (b k) w n)
    (hCell : CellDisjoint p a b w n) {x : X} (k : B)
    (hx : affected p (a k) (b k) w n x) (i : Nat) :
    poolEntry T i x = (T k).table.entry i x := by
  unfold poolEntry
  rw [which_of_mem _ hx (fun l hl => hCell k l x hx hl)]

theorem poolEntry_off (T : ∀ k, IndexedPacket p (a k) (b k) w n)
    (x : X) (hx : ¬∃ k, affected p (a k) (b k) w n x) (i : Nat) :
    poolEntry T i x = none := by
  unfold poolEntry
  rw [which_of_outside _ hx]

noncomputable def poolRaw (T : ∀ k, IndexedPacket p (a k) (b k) w n)
    (hCell : CellDisjoint p a b w n) : RawTable p (allMarks a) (allMarks b) w n where
  entry := poolEntry T
  periodic x := by
    classical
    by_cases hx : ∃ k, affected p (a k) (b k) w n x
    · obtain ⟨k,hk⟩ := hx
      rw [poolEntry_on T hCell k hk, poolEntry_on T hCell k hk, (T k).table.periodic]
    · rw [poolEntry_off T x hx, poolEntry_off T x hx]
  slot i hi x := by
    classical
    by_cases hx : ∃ k, affected p (a k) (b k) w n x
    · obtain ⟨k,hk⟩ := hx
      rw [poolEntry_on T hCell k hk, poolEntry_on T hCell k hk]
      exact raw_slot_in_pool hCell hi hk ((T k).table.slot i hi x)
    · rw [poolEntry_off T x hx, poolEntry_off T x hx]
      exact RawSlot.plain _ ⟨fun ⟨k,hk⟩ => hx ⟨k,i,hi,Or.inl hk⟩,
        fun ⟨k,hk⟩ => hx ⟨k,i,hi,Or.inr hk⟩⟩

variable (j : B → G → Perm X) (hA : ∀ k g, Preserves (j k g) (a k g))
variable (hB : ∀ k g, Preserves (j k g) (b k g))
variable (sep : ∀ k g x, x ∈ a k g → x ∉ b k g)
variable (disj : ∀ g k l x, x ∈ a k g ∪ b k g → x ∈ a l g ∪ b l g → k = l)

theorem pool_partner {x : X} (k : B) (e : Nat)
    (h : sourceAt p w e x ∈ a k (w e).generator ∪ b k (w e).generator) :
    matchedCell (poolMarking p a b j hA hB sep disj) w e x =
      matchedCell (localMarking p (a k) (b k) (j k) (hA k) (hB k) (sep k)) w e x := by
  apply sourceAt_injective p w e
  change sourceAt (poolMarking p a b j hA hB sep disj).original w e
    (matchedCell (poolMarking p a b j hA hB sep disj) w e x) =
    sourceAt (localMarking p (a k) (b k) (j k) (hA k) (hB k) (sep k)).original w e
    (matchedCell (localMarking p (a k) (b k) (j k) (hA k) (hB k) (sep k)) w e x)
  rw [sourceAt_matchedCell, sourceAt_matchedCell]
  exact poolMarking_on p a b j hA hB sep disj k (w e).generator (sourceAt p w e x) h

theorem pool_compatible (T : ∀ k, IndexedPacket p (a k) (b k) w n)
    (hCell : CellDisjoint p a b w n)
    (hComp : ∀ k, CompatibleTable
      (localMarking p (a k) (b k) (j k) (hA k) (hB k) (sep k)) w n (T k).table) :
    CompatibleTable (poolMarking p a b j hA hB sep disj) w n (poolRaw T hCell) := by
  classical
  constructor
  · intro i x e he
    by_cases hX : ∃ k, affected p (a k) (b k) w n x
    · obtain ⟨k,hk⟩ := hX
      change poolEntry T i x = some e at he
      rw [poolEntry_on T hCell k hk] at he
      have hm := (T k).entryMarked i x e he
      change poolEntry T i (matchedCell (poolMarking p a b j hA hB sep disj) w e x) = some e
      rw [pool_partner j hA hB sep disj k e hm.2]
      let y := matchedCell (localMarking p (a k) (b k) (j k) (hA k) (hB k) (sep k)) w e x
      have hy : (T k).table.entry i y = some e := (hComp k).highArc i x e he
      have hy' := (T k).entryMarked i y e hy
      exact (poolEntry_on T hCell k ⟨e,hy'.1,hy'.2⟩ i).trans hy
    · change poolEntry T i x = some e at he
      rw [poolEntry_off T x hX] at he
      cases he
  · intro i hi x e he hn
    by_cases hX : ∃ k, affected p (a k) (b k) w n x
    · obtain ⟨k,hk⟩ := hX
      change poolEntry T i x = some e at he
      change poolEntry T (i+1) x = none at hn
      rw [poolEntry_on T hCell k hk] at he hn
      have hm := (T k).entryMarked i x e he
      rw [pool_partner j hA hB sep disj k e hm.2]
      have hs := (T k).table.slot i hi x
      rw [he,hn] at hs
      have hm' := hs.exit_marked
      change sourceAt p w i (matchedCell (localMarking p (a k) (b k) (j k) (hA k) (hB k) (sep k)) w e x) =
        (poolMarking p a b j hA hB sep disj).matching (w i).generator (sourceAt p w i x)
      rw [poolMarking_on p a b j hA hB sep disj k _ _ hm']
      exact (hComp k).exitArrow i hi x e he hn
    · change poolEntry T i x = some e at he
      rw [poolEntry_off T x hX] at he
      cases he

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.pool_compatible
