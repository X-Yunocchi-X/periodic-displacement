import RootCosetTable

/-! The concrete clean coset pool and singleton root compile into the inputs
of the full native finite sewing theorem. -/
namespace RecurrenceFormal.FinitePacket

open Equiv SignedSewing

variable {Q : Type*} [Group Q] {G D I J K : Type*}
variable {R : Subgroup Q} {ρ : G → Q} {w : D → Nat → Letter G} {n : D → Nat}
variable {c : I → Q} {kind : I → G} {b : J → Q} {rel : J → D}
variable {T : Template R ρ w n c kind b rel} {pol : I → Bool}

theorem rotate_mul (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → G)
    (h : Clean R q c kind) (u v : R) (g : G) :
    rotate R q c kind h (u*v) g = rotate R q c kind h u g * rotate R q c kind h v g := by
  classical
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ Set.range (typedLabel R q c kind g)
  · obtain ⟨⟨r,i⟩,rfl⟩ := hx
    rw [rotate_label, Perm.mul_apply, rotate_label, rotate_label, mul_assoc]
  · simp only [Perm.mul_apply, rotate_outside R q c kind h _ g x hx]

theorem rotate_one (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → G)
    (h : Clean R q c kind) (g : G) : rotate R q c kind h 1 g = 1 := by
  classical
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ Set.range (typedLabel R q c kind g)
  · obtain ⟨⟨r,i⟩,rfl⟩ := hx
    rw [rotate_label, one_mul, Perm.one_apply]
  · rw [rotate_outside R q c kind h _ g x hx, Perm.one_apply]

noncomputable def deckRep (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → G)
    (h : Clean R q c kind) : R →* (G → Perm (Phase R)) where
  toFun u g := rotate R q c kind h u g
  map_one' := funext (rotate_one R q c kind h)
  map_mul' u v := funext (rotate_mul R q c kind h u v)

noncomputable def EntryShape.donorIndex (E : EntryShape T pol)
    (q : Q) (hc : Clean R q b rel) (d : D) :
    IndexedPacket (fun g => rightPerm R (ρ g)) (marks R q c kind pol true)
      (marks R q c kind pol false) (w d) (n d) where
  table := E.extract q hc d
  entryMarked := by
    classical
    intro i x e he
    change E.atPhase q hc d i x = some e at he
    by_cases hx : x ∈ Set.range (typedLabel R q b rel d)
    · obtain ⟨⟨r,⟨j,hj⟩⟩,rfl⟩ := hx
      subst d
      rw [E.atPhase_label] at he
      obtain ⟨hi,a,v,hav⟩ := E.based j i e he
      refine ⟨hi,?_⟩
      cases hpol : pol a with
      | false => exact Or.inr ((T.at_cell_iff q hc pol j r e hi false).2 ⟨a,v,hav,hpol⟩)
      | true => exact Or.inl ((T.at_cell_iff q hc pol j r e hi true).2 ⟨a,v,hav,hpol⟩)
    · rw [E.atPhase_none q hc d i x hx] at he
      cases he

theorem Template.donorAffected (T : Template R ρ w n c kind b rel)
    (q : Q) (pol : I → Bool) (d : D) (x : Phase R)
    (hx : affected (fun g => rightPerm R (ρ g)) (marks R q c kind pol true)
      (marks R q c kind pol false) (w d) (n d) x) :
    x ∈ Set.range (typedLabel R q b rel d) := by
  classical
  by_contra hn
  obtain ⟨i,hi,hm⟩ := hx
  exact hm.elim (T.unrepresented_unmarked q pol d i hi x hn).1
    (T.unrepresented_unmarked q pol d i hi x hn).2

theorem Template.rootAffected (T : Template R ρ w n c kind b rel)
    (pol : I → Bool) (d : D) (x : Phase R)
    (hx : affected (fun g => rightPerm R (ρ g)) (rootMarks R c kind pol true)
      (rootMarks R c kind pol false) (w d) (n d) x) :
    x ∈ Set.range (rootLabel R b rel d) := by
  classical
  by_contra hn
  obtain ⟨i,hi,hm⟩ := hx
  exact hm.elim (T.root_outside pol d i hi x hn).1 (T.root_outside pol d i hi x hn).2

theorem rootPolarityDisjoint (R : Subgroup Q) (c : I → Q) (kind : I → G) (pol : I → Bool)
    (hc : RootClean R c kind) (g : G) (x : Phase R) :
    x ∈ rootMarks R c kind pol true g → x ∉ rootMarks R c kind pol false g := by
  rintro ⟨a,hp,ha⟩ ⟨a',hp',ha'⟩
  have he := hc g (ha.trans ha'.symm)
  subst a'
  rw [hp] at hp'
  cases hp'

/-- A chosen clean and disjoint family in a finite quotient. Conditions
are stated only as no collisions between old same-kind labeled objects. -/
structure SelectedPackets (R : Subgroup Q) (q : K → Q) (c : I → Q) (kind : I → G)
    (b : J → Q) (rel : J → D) : Prop where
  marksClean : ∀ k, Clean R (q k) c kind
  cellsClean : ∀ k, Clean R (q k) b rel
  marksApart : ∀ g k l x, x ∈ Set.range (typedLabel R (q k) c kind g) →
    x ∈ Set.range (typedLabel R (q l) c kind g) → k = l
  cellsApart : ∀ d k l x, x ∈ Set.range (typedLabel R (q k) b rel d) →
    x ∈ Set.range (typedLabel R (q l) b rel d) → k = l
  rootMarksClean : RootClean R c kind
  rootCellsClean : RootClean R b rel
  rootApart : ∀ d k x, x ∈ Set.range (rootLabel R b rel d) →
    x ∉ Set.range (typedLabel R (q k) b rel d)

abbrev donorPos (q : K → Q) (pol : I → Bool) (k : K) (g : G) : Set (Phase R) :=
  marks R (q k) c kind pol true g

abbrev donorNeg (q : K → Q) (pol : I → Bool) (k : K) (g : G) : Set (Phase R) :=
  marks R (q k) c kind pol false g

theorem marks_in_range (q : Q) (pol : I → Bool) (σ : Bool) (g : G) {x : Phase R}
    (hx : x ∈ marks R q c kind pol σ g) : x ∈ Set.range (typedLabel R q c kind g) := by
  obtain ⟨z,_,he⟩ := hx
  exact ⟨z,he⟩

theorem selected_marks_disj (q : K → Q) (pol : I → Bool) (h : SelectedPackets R q c kind b rel)
    (g : G) (k l : K) (x : Phase R)
    (hk : x ∈ marks R (q k) c kind pol true g ∪ marks R (q k) c kind pol false g)
    (hl : x ∈ marks R (q l) c kind pol true g ∪ marks R (q l) c kind pol false g) :
    k = l :=
  h.marksApart g k l x (hk.elim (marks_in_range (q k) pol true g) (marks_in_range (q k) pol false g))
    (hl.elim (marks_in_range (q l) pol true g) (marks_in_range (q l) pol false g))

noncomputable def quotientPortalGroup (ρ : G → Q) (q : K → Q) (pol : I → Bool)
    (h : SelectedPackets R q c kind b rel) (g : G) :
    Subgroup (Perm (allMarks (fun k => marks R (q k) c kind pol true) g)) :=
  (portalAction (p := fun g => rightPerm R (ρ g)) (fun k => deckRep R (q k) c kind (h.marksClean k))
    (fun k u => rotate_preserves_marks R (q k) c kind pol (h.marksClean k) u true)
    (fun k u => rotate_preserves_marks R (q k) c kind pol (h.marksClean k) u false)
    (fun k => marks_disjoint R (q k) c kind pol (h.marksClean k))
    (selected_marks_disj q pol h) g).range

theorem cleanPortals_of_selected_cosets [Finite Q] (E : EntryShape T pol)
    (q : K → Q) (h : SelectedPackets R q c kind b rel) (tg : G) (a : I)
    (hg : kind a = tg) (hp : pol a = true) (hOne : ∀ a', kind a' = tg → a' = a) :
    Nonempty (CleanPortalTables (fun g => rightPerm R (ρ g)) w n tg
      (allMarks (fun k => marks R (q k) c kind pol true))
      (allMarks (fun k => marks R (q k) c kind pol false))
      (rootMarks R c kind pol true) (rootMarks R c kind pol false)
      (quotientPortalGroup ρ q pol h tg) (classOf R (c a))) := by
  apply cleanPortal_of_pool (fun k => deckRep R (q k) c kind (h.marksClean k))
    (fun k u => rotate_preserves_marks R (q k) c kind pol (h.marksClean k) u true)
    (fun k u => rotate_preserves_marks R (q k) c kind pol (h.marksClean k) u false)
    (fun k => marks_disjoint R (q k) c kind pol (h.marksClean k))
    (selected_marks_disj q pol h) (fun d k => E.donorIndex (q k) (h.cellsClean k) d)
  · intro d k l x hx hy
    exact h.cellsApart d k l x (T.donorAffected (q k) pol d x hx) (T.donorAffected (q l) pol d x hy)
  · intro d k u
    exact E.extract_compatible (q k) (h.marksClean k) (h.cellsClean k) u d
  · intro k
    ext x
    constructor
    · rintro ⟨⟨r,a'⟩,hpf,_⟩
      rw [hOne a'.val a'.property, hp] at hpf
      cases hpf
    · simp
  · exact fun d => E.rootIndex h.rootCellsClean d
  · intro d k x hR hD
    exact h.rootApart d k x (T.rootAffected pol d x hR) (T.donorAffected (q k) pol d x hD)
  · exact rootPolarityDisjoint R c kind pol h.rootMarksClean
  · exact (root_degree_one R c kind pol tg a hg hp hOne).1
  · exact (root_degree_one R c kind pol tg a hg hp hOne).2

end RecurrenceFormal.FinitePacket

#print axioms RecurrenceFormal.FinitePacket.deckRep
#print axioms RecurrenceFormal.FinitePacket.cleanPortals_of_selected_cosets
