import FiniteCosetPacket

/-! The finite marked words and exhaustive indexed incidence transport table
before any action or switching takes place. -/
namespace RecurrenceFormal.FinitePacket

open Equiv SignedSewing

variable {Q : Type*} [Group Q] {G D I J : Type*}

def marks (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → G)
    (pol : I → Bool) (b : Bool) (g : G) : Set (Phase R) :=
  { x | ∃ t : Token R kind g, pol t.2.val = b ∧ typedLabel R q c kind g t = x }

theorem rotate_preserves_marks (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → G)
    (pol : I → Bool) (h : Clean R q c kind) (u : R) (b : Bool) (g : G) :
    Preserves (rotate R q c kind h u g) (marks R q c kind pol b g) := by
  intro x
  constructor
  · intro hx
    by_cases hi : x ∈ Set.range (typedLabel R q c kind g)
    · obtain ⟨⟨r,i⟩, rfl⟩ := hi
      obtain ⟨⟨s,j⟩, hj, he⟩ := hx
      rw [rotate_label] at he
      have hij := congrArg Prod.snd (h g he)
      exact ⟨(r,i), (congrArg (fun y => pol y.val) hij).symm.trans hj, rfl⟩
    · rwa [rotate_outside R q c kind h u g x hi] at hx
  · rintro ⟨⟨r,i⟩, hi, rfl⟩
    exact ⟨(u*r,i),hi,(rotate_label R q c kind h u g r i).symm⟩

theorem marks_disjoint (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → G)
    (pol : I → Bool) (h : Clean R q c kind) (g : G) (x : Phase R) :
    x ∈ marks R q c kind pol true g → x ∉ marks R q c kind pol false g := by
  rintro ⟨i, hi, hx⟩ ⟨j, hj, hy⟩
  have he := h g (hx.trans hy.symm)
  subst j
  rw [hi] at hj
  cases hj

noncomputable def packetMarking (R : Subgroup Q) (ρ : G → Q) (q : Q)
    (c : I → Q) (kind : I → G) (pol : I → Bool) (h : Clean R q c kind) (u : R) :
    Marking G (Phase R) where
  original g := rightPerm R (ρ g)
  matching g := rotate R q c kind h u g
  highTarget := marks R q c kind pol true
  highSource := marks R q c kind pol false
  targetPres := rotate_preserves_marks R q c kind pol h u true
  sourcePres := rotate_preserves_marks R q c kind pol h u false
  separated := marks_disjoint R q c kind pol h

/-- A complete occurrence lookup is made once per arrow representative and
signed slot kind, before choosing the coset phase q or any deck coordinate.
An equality of words is checked for each written occurrence. -/
structure Template (R : Subgroup Q) (ρ : G → Q) (w : D → Nat → Letter G) (n : D → Nat)
    (c : I → Q) (kind : I → G) (b : J → Q) (rel : J → D) where
  occ : J → Nat → Option (I × R)
  sourceWord : ∀ j i, i < n (rel j) → ∀ a v, occ j i = some (a,v) →
    kind a = (w (rel j) i).generator ∧
    b j * slotWord ρ (w (rel j)) i = (v : Q) * c a
  complete : ∀ d i, i < n d → ∀ a, kind a = (w d i).generator →
    ∃ j : J, rel j = d ∧ ∃ v : R, occ j i = some (a,v)

variable {R : Subgroup Q} {ρ : G → Q} {w : D → Nat → Letter G} {n : D → Nat}
variable {c : I → Q} {kind : I → G} {b : J → Q} {rel : J → D}

theorem Template.forward (T : Template R ρ w n c kind b rel)
    (q : Q) (j : J) (i : Nat) (hi : i < n (rel j)) {a : I} {v : R}
    (h : T.occ j i = some (a,v)) (r : R) :
    sourceAt (fun g => rightPerm R (ρ g)) (w (rel j)) i (label R q (b j) r) =
      label R q (c a) (r*v) :=
  transport_slot R ρ (w (rel j)) q (b j) (c a) i v r (T.sourceWord j i hi a v h).2

/-- Inverting any actual signed marked occurrence recovers a represented
cell in the finite packet, with the exact transport coordinate. -/
theorem Template.backward (T : Template R ρ w n c kind b rel)
    (q : Q) (d : D) (i : Nat) (hi : i < n d) (x : Phase R) (a : I) (r : R)
    (hkind : kind a = (w d i).generator)
    (hx : sourceAt (fun g => rightPerm R (ρ g)) (w d) i x = label R q (c a) r) :
    ∃ j : J, rel j = d ∧ ∃ v : R, T.occ j i = some (a,v) ∧
      x = label R q (b j) (r*v⁻¹) := by
  obtain ⟨j, hj, v, hv⟩ := T.complete d i hi a hkind
  refine ⟨j,hj,v,hv,?_⟩
  rw [← hj] at hi hx
  exact unique_start_from_mark R ρ (w (rel j)) q (b j) (c a) i v r
    (T.sourceWord j i hi a v hv).2 hx

/-- This exact converse prevents an unlisted overlap or a ghost crossing:
a represented cell has a marked occurrence iff its own slot is marked in
the complete original table, for each polarity separately. -/
theorem Template.at_cell_iff (T : Template R ρ w n c kind b rel)
    (q : Q) (hc : Clean R q b rel) (pol : I → Bool)
    (j : J) (r : R) (i : Nat) (hi : i < n (rel j)) (p : Bool) :
    sourceAt (fun g => rightPerm R (ρ g)) (w (rel j)) i (label R q (b j) r) ∈
      marks R q c kind pol p (w (rel j) i).generator ↔
      ∃ a v, T.occ j i = some (a,v) ∧ pol a = p := by
  constructor
  · rintro ⟨⟨s,a⟩,hp,he⟩
    obtain ⟨j', hj', v, hv, hstart⟩ :=
      T.backward q (rel j) i hi _ a.val s a.property he.symm
    have htyped : typedLabel R q b rel (rel j) (r,⟨j,rfl⟩) =
        typedLabel R q b rel (rel j) (s*v⁻¹,⟨j',hj'⟩) := hstart
    have hj : j = j' := congrArg (fun x => x.2.val) (hc (rel j) htyped)
    subst j'
    exact ⟨a.val,v,hv,hp⟩
  · rintro ⟨a,v,hv,hp⟩
    exact ⟨(r*v,⟨a,(T.sourceWord j i hi a v hv).1⟩),hp,
      (T.forward q j i hi hv r).symm⟩

/-- Every occurrence of a marked arrow on the action graph is in one of
the represented cells; outside their image all slots are unmarked. -/
theorem Template.unrepresented_unmarked (T : Template R ρ w n c kind b rel)
    (q : Q) (pol : I → Bool) (d : D) (i : Nat) (hi : i < n d) (x : Phase R)
    (hx : x ∉ Set.range (typedLabel R q b rel d)) :
    unmarked (fun g => rightPerm R (ρ g)) (marks R q c kind pol true)
      (marks R q c kind pol false) (w d) i x := by
  have hcontra (p : Bool)
      (hm : sourceAt (fun g => rightPerm R (ρ g)) (w d) i x ∈
        marks R q c kind pol p (w d i).generator) : False := by
    obtain ⟨⟨r,a⟩,_,he⟩ := hm
    obtain ⟨j,hj,v,_,h⟩ := T.backward q d i hi x a.val r a.property he.symm
    exact hx ⟨(r*v⁻¹,⟨j,hj⟩),h.symm⟩
  exact ⟨hcontra true,hcontra false⟩

end RecurrenceFormal.FinitePacket

#print axioms RecurrenceFormal.FinitePacket.Template.at_cell_iff
#print axioms RecurrenceFormal.FinitePacket.Template.unrepresented_unmarked
