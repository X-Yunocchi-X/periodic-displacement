import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! Exact finite-set kernel choices needed in the selective argument.
These are algebraic checks after obtaining the finite-index constraints
from the geometry of the malnormal core, not a claimed proof of the
geometric Dehn filling theorem. -/
namespace RecurrenceFormal.WideKernels

variable {G : Type*} [Group G]

/-- Groves–Manning Definition 3.1, with normality tracked separately. -/
def Wide (B N : Subgroup G) (S : Set G) : Prop :=
  ∀ b ∈ B, ∀ s ∈ S, b*s ∈ N → s ∈ B

theorem wide_of_le {B N : Subgroup G} (h : N ≤ B) (S : Set G) : Wide B N S := by
  intro b hb s _ hs
  have h' := B.mul_mem (B.inv_mem hb) (h hs)
  simpa using h'

/-- The trivial kernel on the preserved cyclic peripheral imposes no
new finite (B,S)-wide obstruction, even without assuming B trivial. -/
theorem wide_bot (B : Subgroup G) (S : Set G) : Wide B ⊥ S :=
  wide_of_le bot_le S

/-- Simultaneous avoiding kernels inside all finite-index constraints.
The input for each forbidden element is the precise use of residual
finiteness, and each compatibility constraint must really have finite
index before this theorem can be applied. -/
theorem choose_compatible_kernel {I : Type*} [Finite I]
    (B : I → Subgroup G) (T₀ : Subgroup G) (bad : Finset G)
    (nonidentity : ∀ x ∈ bad, x ≠ 1)
    (hB : ∀ i, (B i).FiniteIndex) [T₀.FiniteIndex]
    (separate : ∀ x : G, x ≠ 1 →
      ∃ K : Subgroup G, K.FiniteIndex ∧ x ∉ K) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧
      (∀ i, N ≤ B i) ∧ N ≤ T₀ ∧ ∀ x ∈ bad, x ∉ N := by
  classical
  have ex (x : ↥bad) : ∃ K : Subgroup G, K.FiniteIndex ∧ x.val ∉ K :=
    separate x.val (nonidentity x.val x.property)
  choose C hC havoid using ex
  let U : Subgroup G := ⨅ i, B i
  let W : Subgroup G := ⨅ x : ↥bad, C x
  let X := U ⊓ T₀ ⊓ W
  letI : U.FiniteIndex := Subgroup.finiteIndex_iInf hB
  letI : W.FiniteIndex := Subgroup.finiteIndex_iInf hC
  letI : X.FiniteIndex := inferInstanceAs ((U ⊓ T₀ ⊓ W).FiniteIndex)
  let N := X.normalCore
  have leX : N ≤ X := Subgroup.normalCore_le X
  refine ⟨N,inferInstance,inferInstance,?_,?_,?_⟩
  · intro i
    exact leX.trans (inf_le_left.trans (inf_le_left.trans (iInf_le B i)))
  · exact leX.trans (inf_le_left.trans inf_le_right)
  · intro x hx hxN
    exact havoid ⟨x,hx⟩ (iInf_le C ⟨x,hx⟩ ((leX hxN).2))

/-- Adding the designated trivial peripheral kernel to the generating set
has no effect on the global normal closure. -/
theorem normalClosure_with_trivial (S : Set G) :
    Subgroup.normalClosure (S ∪ ((⊥ : Subgroup G) : Set G)) =
      Subgroup.normalClosure S := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro x (hx|hx)
    · exact Subgroup.subset_normalClosure hx
    · change x ∈ (⊥ : Subgroup G) at hx
      have h : x = 1 := Subgroup.mem_bot.mp hx
      exact h.symm ▸ (Subgroup.normalClosure S).one_mem
  · exact Subgroup.normalClosure_mono Set.subset_union_left

end RecurrenceFormal.WideKernels

#print axioms RecurrenceFormal.WideKernels.choose_compatible_kernel
#print axioms RecurrenceFormal.WideKernels.normalClosure_with_trivial
