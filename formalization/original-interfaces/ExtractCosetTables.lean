import CosetIncidence

/-! A well-formed original indexed chart template determines the RawTable
and a compatible marking on the actual right-coset action. -/
namespace RecurrenceFormal.FinitePacket

open Equiv SignedSewing

variable {Q : Type*} [Group Q] {G D I J : Type*}
variable {R : Subgroup Q} {ρ : G → Q} {w : D → Nat → Letter G} {n : D → Nat}
variable {c : I → Q} {kind : I → G} {b : J → Q} {rel : J → D}

def enters : Letter G → Bool → Bool
  | .pos _, p => p
  | .neg _, p => !p

structure EntryShape (T : Template R ρ w n c kind b rel) (pol : I → Bool) where
  entry : J → Nat → Option Nat
  periodic : ∀ j, entry j (n (rel j)) = entry j 0
  same : ∀ j i, i < n (rel j) → T.occ j i = none → entry j i = entry j (i+1)
  crossing : ∀ j i, i < n (rel j) → ∀ a v, T.occ j i = some (a,v) →
    if enters (w (rel j) i) (pol a) then entry j i = none ∧ entry j (i+1) = some i
    else ∃ e, entry j i = some e ∧ entry j (i+1) = none
  based : ∀ j i e, entry j i = some e → e < n (rel j) ∧ ∃ a v, T.occ j e = some (a,v)

variable {T : Template R ρ w n c kind b rel} {pol : I → Bool}

noncomputable def EntryShape.atPhase (E : EntryShape T pol) (q : Q)
    (h : Clean R q b rel) (d : D) (i : Nat) (x : Phase R) : Option Nat := by
  classical
  let f := typedLabel R q b rel d
  exact if hx : x ∈ Set.range f then
    E.entry ((Equiv.ofInjective f (h d)).symm ⟨x,hx⟩).2.val i else none

theorem EntryShape.atPhase_label (E : EntryShape T pol) (q : Q)
    (h : Clean R q b rel) (d : D) (i : Nat) (t : Token R rel d) :
    E.atPhase q h d i (typedLabel R q b rel d t) = E.entry t.2.val i := by
  classical
  unfold EntryShape.atPhase
  dsimp only
  rw [dif_pos (Set.mem_range_self t)]
  have hh : (⟨typedLabel R q b rel d t, Set.mem_range_self t⟩ :
      Set.range (typedLabel R q b rel d)) =
    Equiv.ofInjective (typedLabel R q b rel d) (h d) t := rfl
  rw [hh, Equiv.symm_apply_apply]

theorem EntryShape.atPhase_none (E : EntryShape T pol) (q : Q)
    (h : Clean R q b rel) (d : D) (i : Nat) (x : Phase R)
    (hx : x ∉ Set.range (typedLabel R q b rel d)) :
    E.atPhase q h d i x = none := by
  classical
  unfold EntryShape.atPhase
  rw [dif_neg hx]

/-- Raw slot typing is a consequence of the finite descriptor and clean
label maps, including unlisted occurrences. -/
theorem EntryShape.slot_on_label (E : EntryShape T pol) (q : Q)
    (hc : Clean R q b rel) (j : J) (r : R) (i : Nat) (hi : i < n (rel j)) :
    RawSlot (fun g => rightPerm R (ρ g)) (marks R q c kind pol true)
      (marks R q c kind pol false) (w (rel j)) i (label R q (b j) r)
      (E.entry j i) (E.entry j (i+1)) := by
  cases he : T.occ j i with
  | none =>
    rw [← E.same j i hi he]
    apply RawSlot.plain
    constructor
    · intro hh
      obtain ⟨a,v,hv,_⟩ := (T.at_cell_iff q hc pol j r i hi true).mp hh
      rw [he] at hv
      cases hv
    · intro hh
      obtain ⟨a,v,hv,_⟩ := (T.at_cell_iff q hc pol j r i hi false).mp hh
      rw [he] at hv
      cases hv
  | some jv =>
    obtain ⟨a,v⟩ := jv
    have hs := E.crossing j i hi a v he
    cases hW : w (rel j) i with
    | pos g =>
      cases hP : pol a with
      | false =>
        simp only [hW,hP,enters,Bool.false_eq_true,if_false] at hs
        obtain ⟨e, hbeg, hend⟩ := hs
        rw [hbeg,hend]
        apply RawSlot.sourceExit e g hW
        rw [← show (w (rel j) i).generator = g by rw [hW]; rfl]
        exact (T.at_cell_iff q hc pol j r i hi false).mpr ⟨a,v,he,hP⟩
      | true =>
        simp only [hW,hP,enters,if_true] at hs
        rw [hs.1,hs.2]
        apply RawSlot.targetEnter g hW
        rw [← show (w (rel j) i).generator = g by rw [hW]; rfl]
        exact (T.at_cell_iff q hc pol j r i hi true).mpr ⟨a,v,he,hP⟩
    | neg g =>
      cases hP : pol a with
      | false =>
        simp only [hW,hP,enters,Bool.not_false,if_true] at hs
        rw [hs.1,hs.2]
        apply RawSlot.sourceEnter g hW
        rw [← show (w (rel j) i).generator = g by rw [hW]; rfl]
        exact (T.at_cell_iff q hc pol j r i hi false).mpr ⟨a,v,he,hP⟩
      | true =>
        simp only [hW,hP,enters,Bool.not_true,Bool.false_eq_true,if_false] at hs
        obtain ⟨e, hbeg, hend⟩ := hs
        rw [hbeg,hend]
        apply RawSlot.targetExit e g hW
        rw [← show (w (rel j) i).generator = g by rw [hW]; rfl]
        exact (T.at_cell_iff q hc pol j r i hi true).mpr ⟨a,v,he,hP⟩

noncomputable def EntryShape.extract (E : EntryShape T pol) (q : Q)
    (h : Clean R q b rel) (d : D) :
    RawTable (fun g => rightPerm R (ρ g)) (marks R q c kind pol true)
      (marks R q c kind pol false) (w d) (n d) where
  entry i x := E.atPhase q h d i x
  periodic x := by
    classical
    by_cases hx : x ∈ Set.range (typedLabel R q b rel d)
    · obtain ⟨⟨r,⟨j,hj⟩⟩, rfl⟩ := hx
      subst d
      rw [E.atPhase_label, E.atPhase_label, E.periodic]
    · rw [E.atPhase_none q h d (n d) x hx, E.atPhase_none q h d 0 x hx]
  slot i hi x := by
    classical
    by_cases hx : x ∈ Set.range (typedLabel R q b rel d)
    · obtain ⟨⟨r,⟨j,hj⟩⟩, rfl⟩ := hx
      subst d
      rw [E.atPhase_label, E.atPhase_label]
      exact E.slot_on_label q h j r i hi
    · rw [E.atPhase_none q h d i x hx, E.atPhase_none q h d (i+1) x hx]
      exact RawSlot.plain _ (T.unrepresented_unmarked q pol d i hi x hx)

/-- Rotations commute with every written slot transport, not merely with
the counts. In particular this works for an inverse-generator slot. -/
theorem Template.slot_rotation (q : Q) (h : Clean R q c kind) (u : R)
    (j : J) (i : Nat) (hi : i < n (rel j)) (r : R)
    {a : I} {v : R} (he : T.occ j i = some (a,v)) :
    sourceAt (fun g => rightPerm R (ρ g)) (w (rel j)) i (label R q (b j) (u*r)) =
      rotate R q c kind h u (w (rel j) i).generator
        (sourceAt (fun g => rightPerm R (ρ g)) (w (rel j)) i (label R q (b j) r)) := by
  rw [T.forward q j i hi he (u*r), T.forward q j i hi he r]
  have hk := (T.sourceWord j i hi a v he).1
  change label R q (c a) ((u*r)*v) =
    rotate R q c kind h u (w (rel j) i).generator
      (typedLabel R q c kind (w (rel j) i).generator (r*v,⟨a,hk⟩))
  rw [rotate_label]
  change label R q (c a) ((u*r)*v) = label R q (c a) (u*(r*v))
  rw [mul_assoc]

theorem EntryShape.partner_cell (E : EntryShape T pol) (q : Q)
    (h : Clean R q c kind) (u : R) (j : J) (i e : Nat) (r : R) (he : E.entry j i = some e) :
    matchedCell (packetMarking R ρ q c kind pol h u) (w (rel j)) e (label R q (b j) r) =
      label R q (b j) (u*r) := by
  apply sourceAt_injective (packetMarking R ρ q c kind pol h u).original (w (rel j)) e
  rw [sourceAt_matchedCell]
  obtain ⟨hE,a,v,hv⟩ := E.based j i e he
  exact (T.slot_rotation q h u j e hE r hv).symm

/-- A well-formed original finite chart plus same-kind clean injections
gives a genuine compatible old packet, with no post-switch data assumed. -/
theorem EntryShape.extract_compatible (E : EntryShape T pol) (q : Q)
    (hM : Clean R q c kind) (hC : Clean R q b rel) (u : R) (d : D) :
    CompatibleTable (packetMarking R ρ q c kind pol hM u) (w d) (n d) (E.extract q hC d) := by
  classical
  constructor
  · intro i x e he
    by_cases hx : x ∈ Set.range (typedLabel R q b rel d)
    · obtain ⟨⟨r,⟨j,hj⟩⟩, rfl⟩ := hx
      subst d
      change E.atPhase q hC (rel j) i (typedLabel R q b rel (rel j) (r,⟨j,rfl⟩)) = some e at he
      rw [E.atPhase_label] at he
      change E.atPhase q hC (rel j) i
        (matchedCell (packetMarking R ρ q c kind pol hM u) (w (rel j)) e
          (label R q (b j) r)) = some e
      rw [E.partner_cell q hM u j i e r he]
      exact (E.atPhase_label q hC (rel j) i (u*r,⟨j,rfl⟩)).trans he
    · change E.atPhase q hC d i x = some e at he
      rw [E.atPhase_none q hC d i x hx] at he
      cases he
  · intro i hi x e he hnone
    by_cases hx : x ∈ Set.range (typedLabel R q b rel d)
    · obtain ⟨⟨r,⟨j,hj⟩⟩, rfl⟩ := hx
      subst d
      change E.atPhase q hC (rel j) i (typedLabel R q b rel (rel j) (r,⟨j,rfl⟩)) = some e at he
      change E.atPhase q hC (rel j) (i+1) (typedLabel R q b rel (rel j) (r,⟨j,rfl⟩)) = none at hnone
      rw [E.atPhase_label] at he hnone
      change sourceAt _ (w (rel j)) i
        (matchedCell (packetMarking R ρ q c kind pol hM u) (w (rel j)) e (label R q (b j) r)) =
          (packetMarking R ρ q c kind pol hM u).matching (w (rel j) i).generator
            (sourceAt _ (w (rel j)) i (label R q (b j) r))
      rw [E.partner_cell q hM u j i e r he]
      cases hv : T.occ j i with
      | none =>
        have eq := E.same j i hi hv
        rw [he,hnone] at eq
        cases eq
      | some a =>
        obtain ⟨a,v⟩ := a
        exact T.slot_rotation q hM u j i hi r hv
    · change E.atPhase q hC d i x = some e at he
      rw [E.atPhase_none q hC d i x hx] at he
      cases he

theorem incidence_of_clean_coset_template (E : EntryShape T pol) (q : Q)
    (hM : Clean R q c kind) (hC : Clean R q b rel) (u : R) :
    Incidence (packetMarking R ρ q c kind pol hM u) w n :=
  incidence_of_raw_tables _ w n (E.extract q hC) (E.extract_compatible q hM hC u)

end RecurrenceFormal.FinitePacket

#print axioms RecurrenceFormal.FinitePacket.EntryShape.extract_compatible
#print axioms RecurrenceFormal.FinitePacket.incidence_of_clean_coset_template
