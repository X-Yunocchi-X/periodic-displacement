import CuspedPath
import FillingIteration
import Mathlib.Data.Set.Finite.Lattice

/-! Interface to one actual selective filling. The ordinary-height descent
is derived from path comparison in the concrete cusped graph and the
narrow published inputs. The existence of the long filling and the actual
transported cusped-space comparison are not declared as consequences here. -/
namespace RecurrenceFormal.SelectiveApplication

open SelectiveHeight CuspProjection CuspedPath
variable {G K I : Type*} [Group G] [Group K]

theorem finite_diameter [Finite I] (P : I → Subgroup K) (d : K → K → ℕ)
    (left : ∀ a x y, d (a*x) (a*y) = d x y)
    (hf : ∀ i, ((P i : Subgroup K) : Set K).Finite) :
    ∃ D : ℕ, ∀ Q ∈ Set.range P, ∀ g h, g⁻¹*h ∈ Q → d g h ≤ D := by
  let U : Set K := ⋃ i, (P i : Set K)
  have fU : U.Finite := Set.finite_iUnion hf
  obtain ⟨D,hD⟩ := (fU.image (d 1)).bddAbove
  refine ⟨D,?_⟩
  rintro _ ⟨i,rfl⟩ g h hmem
  have hU : g⁻¹*h ∈ U := Set.mem_iUnion.mpr ⟨i,hmem⟩
  have hlen : d 1 (g⁻¹*h) ≤ D := hD ⟨g⁻¹*h,hU,rfl⟩
  have he : d g h = d 1 (g⁻¹*h) := by simpa using left g 1 (g⁻¹*h)
  exact he ▸ hlen

/-- This checks the original 'avoid accidental intersections' and height
parts of a single filling using concrete path and subgroup types.
The near-image premise is precisely the application of the argument
in the proof of Groves–Manning Proposition 4.5; the other imported
parameter is the direction of relative-height monotonicity at n. -/
theorem actual_selective_height_drop [Finite I]
    (H : Subgroup G) (J : Subgroup K)
    (oldFamily : Set (Subgroup G)) (t : K) (P : I → Subgroup K)
    (n M : ℕ) (hn : 0 < n)
    (hmax : ¬ OrdinaryWitness H (n+1))
    (coreCover : ∀ (p : Placement H n), (meet p).Infinite →
      (∀ (m : ℕ) (q : Placement H m), (meet q).Infinite →
        meet q ⊆ meet p → meet p = meet q) →
      ∃ Q ∈ oldFamily, ∃ g : G, meet p ⊆ inConj Q g)
    (mono : RelativeWitness J (insert (Subgroup.zpowers t) (Set.range P)) n →
      RelativeWitness H oldFamily n)
    (finiteP : ∀ i, (P i : Set K).Finite)
    (d : K → K → ℕ) (cusp : Node K I → Node K I → ℕ)
    (pcost : I → K → K → ℕ)
    (dself : ∀ x, d x x = 0)
    (dtriangle : ∀ x y z, d x z ≤ d x y + d y z)
    (dleft : ∀ a x y, d (a*x) (a*y) = d x y)
    (cg : ∀ g (i : ℤ), d g (g*t^i) ≤ i.natAbs)
    (cs : ∀ x, cusp x x = 0)
    (ct : ∀ x y z, cusp x z ≤ cusp x y + cusp y z)
    (ce : ∀ {x y}, Edge t P d pcost x y → cusp x y ≤ 1)
    (cl : ∀ a x y, cusp (.base (a*x)) (.base (a*y)) = cusp (.base x) (.base y))
    (undistorted : ∃ b c : ℕ, ∀ i : ℤ, i.natAbs ≤ b*d 1 (t^i)+c)
    (oldImage : Set (Node K I))
    (noAdepth : ∀ z ∈ oldImage, selectedDepth z = 0)
    (near : ∀ h ∈ J,
      Annotated (Edge t P d pcost) (Close t P d pcost M oldImage)
        (.base 1) (.base h) (cusp (.base 1) (.base h))) :
    ¬ OrdinaryWitness J n := by
  obtain ⟨D,hd⟩ := finite_diameter P d dleft finiteP
  have noPower :=
    excludes_accidental_power t J d (fun x y => cusp (.base x) (.base y)) (Set.range P)
      M 1 D dself dtriangle (fun g i => by simpa [one_mul] using cg g i) hd
      (fun h hh => project_annotated_path noAdepth (near h hh))
      (actual_cusped_upper cg cusp cs ct ce cl)
      (lower_after_conjugating d dtriangle dleft undistorted)
  apply strict_drop_from_selective_step hn (FillingDescent.maximum_captured hmax coreCover) mono
  apply FillingDescent.avoids_family_of_cyclic J _ t _ noPower
  intro Q hQ
  rcases Set.mem_insert_iff.mp hQ with heq | ⟨i,heq⟩
  · exact Or.inl heq
  · exact Or.inr (heq ▸ finiteP i)

end RecurrenceFormal.SelectiveApplication

#print axioms RecurrenceFormal.SelectiveApplication.finite_diameter
#print axioms RecurrenceFormal.SelectiveApplication.actual_selective_height_drop
