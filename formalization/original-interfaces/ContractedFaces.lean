import ReturnMap

/-! The face-permutation part of contracting T-edges in a labelled disk.
Erasing the T-darts leaves the first-return permutation on surviving
darts. This file proves preservation of face cycles (if each old face
has a retained dart) and exact surviving length of each face. It does
not assert that an arbitrary deletion realizes planar forest
contraction on vertex rotations. -/
namespace RecurrenceFormal.ContractedFaces

open Equiv ReturnMap
variable {D : Type*} [Finite D] (old : Perm D) (keep : Set D)

abbrev Faces {X : Type*} (r : Perm X) := Quotient (Perm.SameCycle.setoid r)

noncomputable def inclusion : Faces (ofSection old keep) → Faces old :=
  Quotient.map Subtype.val (fun a b h => (sameCycle_iff (ofSection_spec old keep) a b).mp h)

theorem inclusion_injective : Function.Injective (inclusion old keep) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  apply Quotient.sound
  apply (sameCycle_iff (ofSection_spec old keep) x y).mpr
  exact Quotient.exact h

theorem inclusion_surjective
    (retained : ∀ x : D, ∃ a : keep, old.SameCycle x a.val) :
    Function.Surjective (inclusion old keep) := by
  intro a
  refine Quotient.inductionOn a ?_
  intro x
  obtain ⟨y,hy⟩ := retained x
  exact ⟨Quotient.mk _ y,Quotient.sound hy.symm⟩

noncomputable def faceCorrespondence
    (retained : ∀ x : D, ∃ a : keep, old.SameCycle x a.val) :
    Faces (ofSection old keep) ≃ Faces old :=
  Equiv.ofBijective (inclusion old keep)
    ⟨inclusion_injective old keep,inclusion_surjective old keep retained⟩

/-- Each surviving face has exactly the darts of the original face
that do not belong to the erased edge family. -/
noncomputable def faceDarts (a : keep) :
    {b : keep // (ofSection old keep).SameCycle a b} ≃
      {b : D // b ∈ keep ∧ old.SameCycle a.val b} where
  toFun b := ⟨b.val.val,b.val.property,
    (sameCycle_iff (ofSection_spec old keep) _ _).mp b.property⟩
  invFun b := ⟨⟨b.val,b.property.1⟩,
    (sameCycle_iff (ofSection_spec old keep) _ _).mpr b.property.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

theorem triangle_face_has_three_darts (a : keep)
    (three : Nonempty ({b : D // b ∈ keep ∧ old.SameCycle a.val b} ≃ Fin 3)) :
    Nonempty ({b : keep // (ofSection old keep).SameCycle a b} ≃ Fin 3) := by
  obtain ⟨e⟩ := three
  exact ⟨(faceDarts old keep a).trans e⟩

end RecurrenceFormal.ContractedFaces

#print axioms RecurrenceFormal.ContractedFaces.faceCorrespondence
#print axioms RecurrenceFormal.ContractedFaces.triangle_face_has_three_darts
