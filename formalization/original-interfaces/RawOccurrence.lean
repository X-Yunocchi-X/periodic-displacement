import SignedPortalComposition

/-! Convert a table of original indexed marked occurrences into the signed
incidence certificate. In particular, entry-arrow matching and the unmarked
interiors are derived; they are not additional assumptions. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {X G D : Type*}

def unmarked (p : G → Perm X) (a b : G → Set X) (w : Nat → Letter G)
    (i : Nat) (x : X) : Prop :=
  sourceAt p w i x ∉ a (w i).generator ∧ sourceAt p w i x ∉ b (w i).generator

/-- A raw cell-table row gives the entry position of the active high arc
before and after a slot. The only way to open an arc at slot i records i
itself, not merely the generator or the physical arrow. -/
inductive RawSlot (p : G → Perm X) (a b : G → Set X) (w : Nat → Letter G)
    (i : Nat) (x : X) : Option Nat → Option Nat → Prop
  | plain (entry : Option Nat) (h : unmarked p a b w i x) :
      RawSlot p a b w i x entry entry
  | targetEnter (g : G) (e : w i = .pos g) (h : sourceAt p w i x ∈ a g) :
      RawSlot p a b w i x none (some i)
  | targetExit (entry : Nat) (g : G) (e : w i = .neg g) (h : sourceAt p w i x ∈ a g) :
      RawSlot p a b w i x (some entry) none
  | sourceEnter (g : G) (e : w i = .neg g) (h : sourceAt p w i x ∈ b g) :
      RawSlot p a b w i x none (some i)
  | sourceExit (entry : Nat) (g : G) (e : w i = .pos g) (h : sourceAt p w i x ∈ b g) :
      RawSlot p a b w i x (some entry) none

structure RawTable (p : G → Perm X) (a b : G → Set X)
    (w : Nat → Letter G) (n : Nat) where
  entry : Nat → X → Option Nat
  periodic : ∀ x, entry n x = entry 0 x
  slot : ∀ i < n, ∀ x, RawSlot p a b w i x (entry i x) (entry (i+1) x)

theorem RawSlot.unmarked_of_same {p : G → Perm X} {a b : G → Set X}
    {w : Nat → Letter G} {i : Nat} {x : X} {j : Option Nat}
    (h : RawSlot p a b w i x j j) : unmarked p a b w i x := by
  cases h with
  | plain j h => exact h

variable {m : Marking G X} {w : Nat → Letter G} {n : Nat}

def RawTable.high (T : RawTable m.original m.highTarget m.highSource w n) (i : Nat) : Set X :=
  { x | ∃ j, T.entry i x = some j }

structure CompatibleTable (m : Marking G X) (w : Nat → Letter G) (n : Nat)
    (T : RawTable m.original m.highTarget m.highSource w n) : Prop where
  highArc : ∀ i x j, T.entry i x = some j → T.entry i (matchedCell m w j x) = some j
  exitArrow : ∀ i < n, ∀ x j, T.entry i x = some j → T.entry (i+1) x = none →
    sourceAt m.original w i (matchedCell m w j x) =
      m.matching (w i).generator (sourceAt m.original w i x)

/-- The switched chart is an output, not another input to the raw check. -/
def RawTable.chart (T : RawTable m.original m.highTarget m.highSource w n)
    (ct : CompatibleTable m w n T) : Chart m w n :=
  Chart.fromEntry m w n T.high (fun i x => (T.entry i x).getD 0)
    (by
      rintro i x ⟨j, hj⟩
      exact ⟨j, by simpa only [hj, Option.getD_some] using ct.highArc i x j hj⟩)
    (by
      rintro i x ⟨j, hj⟩
      simp only [hj, Option.getD_some, ct.highArc i x j hj])
    (by
      ext x
      change (∃ j, T.entry n x = some j) ↔ (∃ j, T.entry 0 x = some j)
      rw [T.periodic])
    (by
      intro x _
      change (T.entry n x).getD 0 = (T.entry 0 x).getD 0
      rw [T.periodic])

theorem RawTable.transport_none (T : RawTable m.original m.highTarget m.highSource w n)
    (ct : CompatibleTable m w n T) {i : Nat} {x : X} (h : T.entry i x = none) :
    (T.chart ct).transport i x = x := by
  apply Chart.transport_low
  rintro ⟨j, hj⟩
  rw [h] at hj
  cases hj

theorem RawTable.transport_some (T : RawTable m.original m.highTarget m.highSource w n)
    (ct : CompatibleTable m w n T) {i j : Nat} {x : X} (h : T.entry i x = some j) :
    (T.chart ct).transport i x = matchedCell m w j x := by
  rw [Chart.transport_high _ (show x ∈ (T.chart ct).high i from ⟨j,h⟩)]
  change matchedCell m w ((T.entry i x).getD 0) x = _
  rw [h]
  rfl

theorem RawTable.matched_some (T : RawTable m.original m.highTarget m.highSource w n)
    (ct : CompatibleTable m w n T) {i j : Nat} {x : X} (h : T.entry i x = some j) :
    (T.chart ct).matched i x = matchedCell m w j x := by
  change matchedCell m w ((T.entry i x).getD 0) x = _
  rw [h]
  rfl

/-- The raw high-arc checks imply every typed signed slot, including the
unmarked interior at the independently computed partner cell. -/
theorem RawTable.valid (T : RawTable m.original m.highTarget m.highSource w n)
    (ct : CompatibleTable m w n T) : ∀ i < n, ∀ x, ValidSlot (T.chart ct) i x := by
  intro i hi x
  generalize e₀ : T.entry i x = l
  generalize e₁ : T.entry (i+1) x = r
  have h := T.slot i hi x
  rw [e₀,e₁] at h
  cases h with
  | plain j hu =>
      cases l with
      | none =>
          have hlt := T.transport_none ct e₀
          have hrt := T.transport_none ct e₁
          exact ValidSlot.plain (hlt.trans hrt.symm) (by simpa only [hlt] using hu.1)
            (by simpa only [hlt] using hu.2)
      | some j =>
          have hlt := T.transport_some ct e₀
          have hrt := T.transport_some ct e₁
          have h' := T.slot i hi (matchedCell m w j x)
          rw [ct.highArc i x j e₀, ct.highArc (i+1) x j e₁] at h'
          have hh := h'.unmarked_of_same
          exact ValidSlot.plain (hlt.trans hrt.symm) (by simpa only [hlt] using hh.1)
            (by simpa only [hlt] using hh.2)
  | targetEnter g e hm =>
      refine ValidSlot.targetPos g e ?_ ⟨i,e₁⟩ hm ?_
      · rintro ⟨j, hj⟩
        rw [e₀] at hj
        cases hj
      · rw [T.matched_some ct e₁, sourceAt_matchedCell, e]
        rfl
  | targetExit j g e hm =>
      refine ValidSlot.targetNeg g e ⟨j,e₀⟩ ?_ hm ?_
      · rintro ⟨j, hj⟩
        rw [e₁] at hj
        cases hj
      · rw [T.matched_some ct e₀]
        simpa only [e, Letter.generator] using ct.exitArrow i hi x j e₀ e₁
  | sourceEnter g e hm =>
      refine ValidSlot.sourceNeg g e ?_ ⟨i,e₁⟩ hm ?_
      · rintro ⟨j, hj⟩
        rw [e₀] at hj
        cases hj
      · rw [T.matched_some ct e₁, sourceAt_matchedCell, e]
        rfl
  | sourceExit j g e hm =>
      refine ValidSlot.sourcePos g e ⟨j,e₀⟩ ?_ hm ?_
      · rintro ⟨j, hj⟩
        rw [e₁] at hj
        cases hj
      · rw [T.matched_some ct e₀]
        simpa only [e, Letter.generator] using ct.exitArrow i hi x j e₀ e₁

theorem incidence_of_raw_tables (m : Marking G X) (w : D → Nat → Letter G)
    (n : D → Nat) (T : ∀ d, RawTable m.original m.highTarget m.highSource (w d) (n d))
    (compatible : ∀ d, CompatibleTable m (w d) (n d) (T d)) :
    Incidence m w n :=
  ⟨fun d => (T d).chart (compatible d), fun d => (T d).valid (compatible d)⟩

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.RawTable.valid
#print axioms RecurrenceFormal.SignedSewing.incidence_of_raw_tables
