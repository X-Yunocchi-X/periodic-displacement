import PoolPortals

/-! At the protected root the transports in R are absorbed by the left
R-coset. This is a single copy, not a supposedly clean regular R-packet at 1. -/
namespace RecurrenceFormal.FinitePacket

open Equiv SignedSewing

variable {Q : Type*} [Group Q] {G D I J : Type*}
variable {R : Subgroup Q} {ρ : G → Q} {w : D → Nat → Letter G} {n : D → Nat}
variable {c : I → Q} {kind : I → G} {b : J → Q} {rel : J → D}

theorem root_absorb (R : Subgroup Q) (r : R) (c : Q) :
    classOf R ((r : Q)*c) = classOf R c := by
  apply class_eq.mpr
  rw [show c * ((r : Q)*c)⁻¹ = (r : Q)⁻¹ by group]
  exact R.inv_mem r.property

def rootLabel {K L : Type*} (R : Subgroup Q) (word : K → Q) (kind : K → L)
    (d : L) (k : {k : K // kind k = d}) : Phase R := classOf R (word k.val)

def RootClean {K L : Type*} (R : Subgroup Q) (word : K → Q) (kind : K → L) : Prop :=
  ∀ d, Function.Injective (rootLabel R word kind d)

def rootMarks (R : Subgroup Q) (c : I → Q) (kind : I → G) (pol : I → Bool) (σ : Bool) (g : G) :
    Set (Phase R) :=
  {x | ∃ a : {a : I // kind a = g}, pol a.val = σ ∧ rootLabel R c kind g a = x}

variable {T : Template R ρ w n c kind b rel} {pol : I → Bool}

theorem Template.root_forward (T : Template R ρ w n c kind b rel)
    (j : J) (i : Nat) (hi : i < n (rel j)) {a : I} {v : R} (hv : T.occ j i = some (a,v)) :
    sourceAt (fun g => rightPerm R (ρ g)) (w (rel j)) i (classOf R (b j)) = classOf R (c a) := by
  rw [source_coset, (T.sourceWord j i hi a v hv).2, root_absorb]

theorem Template.root_backward (T : Template R ρ w n c kind b rel)
    (d : D) (i : Nat) (hi : i < n d) (x : Phase R) (a : I)
    (ha : kind a = (w d i).generator)
    (hx : sourceAt (fun g => rightPerm R (ρ g)) (w d) i x = classOf R (c a)) :
    ∃ j : J, rel j = d ∧ ∃ v : R, T.occ j i = some (a,v) ∧ x = classOf R (b j) := by
  obtain ⟨j,hj,v,hv⟩ := T.complete d i hi a ha
  refine ⟨j,hj,v,hv,?_⟩
  rw [← hj] at hi hx
  exact sourceAt_injective _ _ _ (hx.trans (T.root_forward j i hi hv).symm)

theorem Template.root_at_cell (T : Template R ρ w n c kind b rel) (hc : RootClean R b rel)
    (pol : I → Bool) (j : J) (i : Nat) (hi : i < n (rel j)) (σ : Bool) :
    sourceAt (fun g => rightPerm R (ρ g)) (w (rel j)) i (classOf R (b j)) ∈
      rootMarks R c kind pol σ (w (rel j) i).generator ↔
      ∃ a v, T.occ j i = some (a,v) ∧ pol a = σ := by
  constructor
  · rintro ⟨a,hp,he⟩
    obtain ⟨j',hj',v,hv,hcell⟩ :=
      T.root_backward (rel j) i hi _ a.val a.property he.symm
    have hlabel : rootLabel R b rel (rel j) ⟨j,rfl⟩ =
        rootLabel R b rel (rel j) ⟨j',hj'⟩ := hcell
    have hj : j = j' := congrArg Subtype.val (hc (rel j) hlabel)
    subst j'
    exact ⟨a.val,v,hv,hp⟩
  · rintro ⟨a,v,hv,hp⟩
    exact ⟨⟨a,(T.sourceWord j i hi a v hv).1⟩,hp,(T.root_forward j i hi hv).symm⟩

theorem Template.root_outside (T : Template R ρ w n c kind b rel)
    (pol : I → Bool) (d : D) (i : Nat) (hi : i < n d) (x : Phase R)
    (hx : x ∉ Set.range (rootLabel R b rel d)) :
    unmarked (fun g => rightPerm R (ρ g)) (rootMarks R c kind pol true)
      (rootMarks R c kind pol false) (w d) i x := by
  have hcontra (σ : Bool) (hm : sourceAt (fun g => rightPerm R (ρ g)) (w d) i x ∈
      rootMarks R c kind pol σ (w d i).generator) : False := by
    obtain ⟨a,_,he⟩ := hm
    obtain ⟨j,hj,v,_,h⟩ := T.root_backward d i hi x a.val a.property he.symm
    exact hx ⟨⟨j,hj⟩,h.symm⟩
  exact ⟨hcontra true,hcontra false⟩

noncomputable def EntryShape.rootEntry (E : EntryShape T pol)
    (hc : RootClean R b rel) (d : D) (i : Nat) (x : Phase R) : Option Nat := by
  classical
  let f := rootLabel R b rel d
  exact if hx : x ∈ Set.range f then
    E.entry ((Equiv.ofInjective f (hc d)).symm ⟨x,hx⟩).val i else none

theorem EntryShape.rootEntry_label (E : EntryShape T pol) (hc : RootClean R b rel) (d : D)
    (i : Nat) (j : {j : J // rel j = d}) :
    E.rootEntry hc d i (rootLabel R b rel d j) = E.entry j.val i := by
  classical
  unfold EntryShape.rootEntry
  dsimp only
  rw [dif_pos (Set.mem_range_self j)]
  have hh : (⟨rootLabel R b rel d j, Set.mem_range_self j⟩ : Set.range (rootLabel R b rel d)) =
      Equiv.ofInjective (rootLabel R b rel d) (hc d) j := rfl
  rw [hh, Equiv.symm_apply_apply]

theorem EntryShape.rootEntry_none (E : EntryShape T pol) (hc : RootClean R b rel)
    (d : D) (i : Nat) (x : Phase R) (hx : x ∉ Set.range (rootLabel R b rel d)) :
    E.rootEntry hc d i x = none := by
  classical
  unfold EntryShape.rootEntry
  rw [dif_neg hx]

theorem EntryShape.root_slot (E : EntryShape T pol) (hc : RootClean R b rel)
    (j : J) (i : Nat) (hi : i < n (rel j)) :
    RawSlot (fun g => rightPerm R (ρ g)) (rootMarks R c kind pol true)
      (rootMarks R c kind pol false) (w (rel j)) i (classOf R (b j))
      (E.entry j i) (E.entry j (i+1)) := by
  cases he : T.occ j i with
  | none =>
    rw [← E.same j i hi he]
    apply RawSlot.plain
    have hh (σ : Bool) (hm : sourceAt (fun g => rightPerm R (ρ g)) (w (rel j)) i
        (classOf R (b j)) ∈ rootMarks R c kind pol σ (w (rel j) i).generator) : False := by
      obtain ⟨a,v,hv,_⟩ := (T.root_at_cell hc pol j i hi σ).mp hm
      rw [he] at hv
      cases hv
    exact ⟨hh true,hh false⟩
  | some av =>
    obtain ⟨a,v⟩ := av
    have hs := E.crossing j i hi a v he
    have hmark := (T.root_at_cell hc pol j i hi (pol a)).mpr ⟨a,v,he,rfl⟩
    cases hW : w (rel j) i with
    | pos g =>
      cases hP : pol a with
      | false =>
        simp only [hW,hP,enters,Bool.false_eq_true,if_false] at hs
        obtain ⟨e,hbeg,hend⟩ := hs
        rw [hbeg,hend]
        exact RawSlot.sourceExit e g hW (by simpa only [hW,hP,Letter.generator] using hmark)
      | true =>
        simp only [hW,hP,enters,if_true] at hs
        rw [hs.1,hs.2]
        exact RawSlot.targetEnter g hW (by simpa only [hW,hP,Letter.generator] using hmark)
    | neg g =>
      cases hP : pol a with
      | false =>
        simp only [hW,hP,enters,Bool.not_false,if_true] at hs
        rw [hs.1,hs.2]
        exact RawSlot.sourceEnter g hW (by simpa only [hW,hP,Letter.generator] using hmark)
      | true =>
        simp only [hW,hP,enters,Bool.not_true,Bool.false_eq_true,if_false] at hs
        obtain ⟨e,hbeg,hend⟩ := hs
        rw [hbeg,hend]
        exact RawSlot.targetExit e g hW (by simpa only [hW,hP,Letter.generator] using hmark)

noncomputable def EntryShape.rootIndex (E : EntryShape T pol)
    (hc : RootClean R b rel) (d : D) :
    IndexedPacket (fun g => rightPerm R (ρ g)) (rootMarks R c kind pol true)
      (rootMarks R c kind pol false) (w d) (n d) where
  table :=
    { entry := E.rootEntry hc d
      periodic := by
        classical
        intro x
        by_cases hx : x ∈ Set.range (rootLabel R b rel d)
        · obtain ⟨⟨j,hj⟩,rfl⟩ := hx
          subst d
          rw [E.rootEntry_label, E.rootEntry_label, E.periodic]
        · rw [E.rootEntry_none hc d (n d) x hx, E.rootEntry_none hc d 0 x hx]
      slot := by
        classical
        intro i hi x
        by_cases hx : x ∈ Set.range (rootLabel R b rel d)
        · obtain ⟨⟨j,hj⟩,rfl⟩ := hx
          subst d
          rw [E.rootEntry_label, E.rootEntry_label]
          exact E.root_slot hc j i hi
        · rw [E.rootEntry_none hc d i x hx, E.rootEntry_none hc d (i+1) x hx]
          exact RawSlot.plain _ (T.root_outside pol d i hi x hx) }
  entryMarked := by
    classical
    intro i x e he
    change E.rootEntry hc d i x = some e at he
    by_cases hx : x ∈ Set.range (rootLabel R b rel d)
    · obtain ⟨⟨j,hj⟩,rfl⟩ := hx
      subst d
      rw [E.rootEntry_label] at he
      obtain ⟨hi,a,v,hav⟩ := E.based j i e he
      refine ⟨hi,?_⟩
      cases hpol : pol a with
      | false => exact Or.inr ((T.root_at_cell hc pol j e hi false).2 ⟨a,v,hav,hpol⟩)
      | true => exact Or.inl ((T.root_at_cell hc pol j e hi true).2 ⟨a,v,hav,hpol⟩)
    · rw [E.rootEntry_none hc d i x hx] at he
      cases he

theorem root_degree_one (R : Subgroup Q) (c : I → Q) (kind : I → G) (pol : I → Bool)
    (g : G) (a : I) (hg : kind a = g) (hp : pol a = true)
    (hOne : ∀ a', kind a' = g → a' = a) :
    rootMarks R c kind pol true g = {classOf R (c a)} ∧
      rootMarks R c kind pol false g = ∅ := by
  constructor
  · ext x
    constructor
    · rintro ⟨a', _, he⟩
      have h := hOne a'.val a'.property
      change x = classOf R (c a)
      exact he.symm.trans (congrArg (fun z => classOf R (c z)) h)
    · rintro rfl
      exact ⟨⟨a,hg⟩,hp,rfl⟩
  · ext x
    constructor
    · rintro ⟨a', hpf, _⟩
      rw [hOne a'.val a'.property, hp] at hpf
      cases hpf
    · simp

end RecurrenceFormal.FinitePacket

#print axioms RecurrenceFormal.FinitePacket.root_absorb
#print axioms RecurrenceFormal.FinitePacket.EntryShape.rootIndex
#print axioms RecurrenceFormal.FinitePacket.root_degree_one
