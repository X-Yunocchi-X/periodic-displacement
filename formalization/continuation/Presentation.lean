import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! The actual one-relator group and the high-chain subgroup. We use ordinary
permutation composition: a word gh acts by first h and then g. -/
namespace RecurrenceFormal.Presentation

open Equiv

inductive Generator
  | shift
  | value
  deriving DecidableEq

def freeT : FreeGroup Generator := FreeGroup.of Generator.shift
def freeF : FreeGroup Generator := FreeGroup.of Generator.value

def rel (k : ℕ) : FreeGroup Generator := freeF ^ 2 * (freeT ^ k * freeF * freeT)⁻¹
def Gamma (k : ℕ) := PresentedGroup ({rel k} : Set (FreeGroup Generator))

instance (k : ℕ) : Group (Gamma k) := inferInstanceAs (Group (PresentedGroup ({rel k} : Set _)))

def T (k : ℕ) : Gamma k := PresentedGroup.of Generator.shift
def F (k : ℕ) : Gamma k := PresentedGroup.of Generator.value

theorem relation (k : ℕ) : F k ^ 2 = T k ^ k * F k * T k := by
  have h : PresentedGroup.mk ({rel k} : Set (FreeGroup Generator)) (rel k) = 1 :=
    PresentedGroup.one_of_mem rfl
  have E : F k ^ 2 * (T k ^ k * F k * T k)⁻¹ = 1 := by
    simpa only [rel, freeT, freeF, map_pow, map_mul, map_inv, T, F, PresentedGroup.of] using h
  exact eq_of_mul_inv_eq_one E

/-- Universal property specialized to the exact paper relation. -/
def representation {G : Type*} [Group G] (k : ℕ) (t f : G)
    (h : f ^ 2 = t ^ k * f * t) : Gamma k →* G :=
  PresentedGroup.toGroup (f := fun x : Generator => match x with
    | .shift => t
    | .value => f) (rels := {rel k}) (by
      intro g hg
      have hg' : g = rel k := hg
      subst g
      simp [rel, freeT, freeF, h]
      group)

@[simp] theorem representation_T {G : Type*} [Group G] (k : ℕ) (t f : G)
    (h : f ^ 2 = t ^ k * f * t) : representation k t f h (T k) = t := by
  exact PresentedGroup.toGroup.of _

@[simp] theorem representation_F {G : Type*} [Group G] (k : ℕ) (t f : G)
    (h : f ^ 2 = t ^ k * f * t) : representation k t f h (F k) = f := by
  exact PresentedGroup.toGroup.of _

theorem representation_unique {G : Type*} [Group G] (k : ℕ) (ρ : Gamma k →* G) :
    representation k (ρ (T k)) (ρ (F k))
      (by simpa only [map_pow, map_mul] using congrArg ρ (relation k)) = ρ := by
  apply PresentedGroup.ext
  intro g
  cases g
  · exact representation_T _ _ _ _
  · exact representation_F _ _ _ _

/-- P_j and Q_j, with Fin index j=0 representing the paper's first mark. -/
def P (k : ℕ) (j : Fin (k+1)) : Gamma k := T k ^ (k*(j.val+1)) * F k
def Q (k : ℕ) (j : Fin (k+1)) : Gamma k :=
  if j.val = 0 then T k ^ (k*(k+2)) * F k else T k ^ (j.val-1)
def chartWord (k : ℕ) (j : Fin (k+1)) : Gamma k := (Q k j)⁻¹ * F k * P k j
def L (k : ℕ) : Subgroup (Gamma k) := Subgroup.closure (Set.range (chartWord k))

theorem chartWord_mem (k : ℕ) (j : Fin (k+1)) : chartWord k j ∈ L k :=
  Subgroup.subset_closure ⟨j, rfl⟩

/-- A root fixed by the high-chain subgroup is precisely a root with all the
abstract chart identities. This is not a hypothesis about numerical indices. -/
theorem fixes_L_iff {X : Type*} {k : ℕ} (ρ : Gamma k →* Perm X) (o : X) :
    (∀ g ∈ L k, ρ g o = o) ↔ ∀ j, ρ (F k) (ρ (P k j) o) = ρ (Q k j) o := by
  let K : Subgroup (Gamma k) :=
    { carrier := {g | ρ g o = o}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change ρ (a*b) o = o
        change ρ a o = o at ha
        change ρ b o = o at hb
        rw [map_mul, Perm.mul_apply, hb, ha]
      inv_mem' := by
        intro a ha
        change ρ a⁻¹ o = o
        change ρ a o = o at ha
        rw [map_inv]
        exact (ρ a).symm_apply_eq.mpr ha.symm }
  have hj (j : Fin (k+1)) : chartWord k j ∈ K ↔
      ρ (F k) (ρ (P k j) o) = ρ (Q k j) o := by
    change ρ (chartWord k j) o = o ↔ _
    simp only [chartWord, map_mul, map_inv, Perm.mul_apply]
    change (ρ (Q k j)).symm (ρ (F k) (ρ (P k j) o)) = o ↔ _
    exact Equiv.symm_apply_eq _
  change (L k ≤ K) ↔ _
  constructor
  · exact fun h j => (hj j).mp (h (chartWord_mem k j))
  · intro h
    apply (Subgroup.closure_le K).mpr
    rintro _ ⟨j, rfl⟩
    exact (hj j).mpr (h j)

/-- The two low chart loops and T generate the ambient group (k≥2). -/
theorem chart_and_shift_generate (k : ℕ) (hk : 2 ≤ k) :
    Subgroup.closure ({T k} ∪ (L k : Set (Gamma k))) = ⊤ := by
  let U : Subgroup (Gamma k) := Subgroup.closure ({T k} ∪ (L k : Set (Gamma k)))
  have ht : T k ∈ U := Subgroup.subset_closure (Or.inl rfl)
  have hj (j : Fin (k+1)) : chartWord k j ∈ U :=
    Subgroup.subset_closure (Or.inr (chartWord_mem k j))
  let j2 : Fin (k+1) := ⟨1, by omega⟩
  let j3 : Fin (k+1) := ⟨2, by omega⟩
  have h2 : F k * T k ^ (k*2) * F k ∈ U := by
    simpa [chartWord, Q, P, j2, mul_assoc] using hj j2
  have he3 : T k * chartWord k j3 = F k * T k ^ (k*3) * F k := by
    simp [chartWord, Q, P, j3]
    group
  have h3 : F k * T k ^ (k*3) * F k ∈ U :=
    he3 ▸ U.mul_mem ht (hj j3)
  have e32 : (F k * T k ^ (k*2) * F k)⁻¹ * (F k * T k ^ (k*3) * F k) =
      (F k)⁻¹ * T k ^ k * F k := by
    rw [pow_mul, pow_mul]
    group
  have h32 : (F k)⁻¹ * T k ^ k * F k ∈ U :=
    e32 ▸ U.mul_mem (U.inv_mem h2) h3
  have he : (F k)⁻¹ * T k ^ k * F k = F k * (T k)⁻¹ := by
    calc
      (F k)⁻¹ * T k ^ k * F k = (F k)⁻¹ * (T k ^ k * F k * T k) * (T k)⁻¹ := by
        group
      _ = F k * (T k)⁻¹ := by
        rw [← relation k]
        group
  have hf : F k ∈ U := by
    have h := U.mul_mem (he ▸ h32) ht
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h
  apply top_unique
  intro g _
  apply PresentedGroup.generated_by (H := U) (rels := {rel k}) _ g
  intro j
  cases j
  · exact ht
  · exact hf

/-- View a permutation representation as a genuine left action. -/
def action {X : Type*} {k : ℕ} (ρ : Gamma k →* Perm X) : MulAction (Gamma k) X where
  smul g x := ρ g x
  one_smul x := by
    change ρ 1 x = x
    rw [map_one, Perm.one_apply]
  mul_smul g h x := by
    change ρ (g*h) x = ρ g (ρ h x)
    rw [map_mul, Perm.mul_apply]

/-- With the usual (left) action convention, phase x=ρ(g)(o) corresponds to
the actual coset g Stab(o). No normality of the subgroup is needed. -/
noncomputable def cosetPhase {X : Type*} {k : ℕ} (ρ : Gamma k →* Perm X) (o : X)
    (h : ∀ x, ∃ n : ℕ, (ρ (T k) ^ n) o = x) :
    letI := action ρ
    Gamma k ⧸ MulAction.stabilizer (Gamma k) o ≃ X := by
  letI := action ρ
  let K := MulAction.stabilizer (Gamma k) o
  refine Equiv.ofBijective (MulAction.ofQuotientStabilizer (Gamma k) o) ⟨?_, ?_⟩
  · exact MulAction.injective_ofQuotientStabilizer (Gamma k) o
  · intro x
    obtain ⟨n, hn⟩ := h x
    refine ⟨QuotientGroup.mk (T k ^ n), ?_⟩
    rw [MulAction.ofQuotientStabilizer_mk]
    change ρ (T k ^ n) o = x
    simpa only [map_pow] using hn

theorem cosetPhase_mk {X : Type*} {k : ℕ} (ρ : Gamma k →* Perm X) (o : X)
    (h : ∀ x, ∃ n : ℕ, (ρ (T k) ^ n) o = x) (g : Gamma k) :
    letI := action ρ
    cosetPhase ρ o h (QuotientGroup.mk g) = ρ g o := rfl

/-- Index form of the single-cycle requirement in ordinary composition. -/
theorem shift_times_stabilizer {X : Type*} {k : ℕ} (ρ : Gamma k →* Perm X) (o : X)
    (h : ∀ x, ∃ n : ℕ, (ρ (T k) ^ n) o = x) (g : Gamma k) :
    letI := action ρ
    ∃ (n : ℕ) (s : Gamma k), s ∈ MulAction.stabilizer (Gamma k) o ∧ g = T k ^ n * s := by
  letI := action ρ
  obtain ⟨n, hn⟩ := h (ρ g o)
  refine ⟨n, (T k ^ n)⁻¹ * g, ?_, by group⟩
  change ρ ((T k ^ n)⁻¹ * g) o = o
  rw [map_mul, map_inv, map_pow, Perm.mul_apply, ← hn]
  exact (ρ (T k) ^ n).symm_apply_apply o

/-- Right action in the same group, obtained by inversion of the ordinary
left action. If words are read chronologically with unchanged generator
arrows, use the opposite group instead; this lemma records the convention. -/
def rightAct {X : Type*} {k : ℕ} (ρ : Gamma k →* Perm X) (x : X) (g : Gamma k) : X :=
  ρ g⁻¹ x

theorem rightAct_mul {X : Type*} {k : ℕ} (ρ : Gamma k →* Perm X) (x : X) (g h : Gamma k) :
    rightAct ρ x (g*h) = rightAct ρ (rightAct ρ x g) h := by
  simp only [rightAct, mul_inv_rev, map_mul, Perm.mul_apply]

/-- Equality of root images in the right action is equality of actual right
cosets of the stabilizer, without normality. -/
theorem rightAct_coset_iff {X : Type*} {k : ℕ} (ρ : Gamma k →* Perm X) (o : X)
    (g h : Gamma k) :
    letI := action ρ
    rightAct ρ o g = rightAct ρ o h ↔ h*g⁻¹ ∈ MulAction.stabilizer (Gamma k) o := by
  letI := action ρ
  change ρ g⁻¹ o = ρ h⁻¹ o ↔ ρ (h*g⁻¹) o = o
  rw [map_mul, Perm.mul_apply]
  constructor
  · intro hEq
    rw [hEq, ← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Perm.one_apply]
  · intro hEq
    have hh := congrArg (fun x => ρ h⁻¹ x) hEq
    simpa only [← Perm.mul_apply, ← map_mul, inv_mul_cancel_left] using hh

/-- Right-coset factorization Γ = Stab(o)〈T〉 in natural composition. -/
theorem stabilizer_times_shift {X : Type*} {k : ℕ} (ρ : Gamma k →* Perm X) (o : X)
    (h : ∀ x, ∃ n : ℕ, (ρ (T k) ^ n) o = x) (g : Gamma k) :
    letI := action ρ
    ∃ (n : ℤ) (s : Gamma k), s ∈ MulAction.stabilizer (Gamma k) o ∧ g = s*T k ^ n := by
  letI := action ρ
  obtain ⟨n, s, hs, hg⟩ := shift_times_stabilizer ρ o h g⁻¹
  refine ⟨-(n : ℤ), s⁻¹, Subgroup.inv_mem _ hs, ?_⟩
  simpa only [inv_inv, mul_inv_rev, zpow_neg, zpow_natCast] using congrArg Inv.inv hg

end RecurrenceFormal.Presentation

#print axioms RecurrenceFormal.Presentation.representation_unique
#print axioms RecurrenceFormal.Presentation.fixes_L_iff
#print axioms RecurrenceFormal.Presentation.chart_and_shift_generate
#print axioms RecurrenceFormal.Presentation.cosetPhase_mk
#print axioms RecurrenceFormal.Presentation.rightAct_coset_iff
#print axioms RecurrenceFormal.Presentation.stabilizer_times_shift
