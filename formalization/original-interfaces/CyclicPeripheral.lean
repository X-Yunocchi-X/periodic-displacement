import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! Character and finite-normal-subgroup checks used by the selective
source. The cyclic-centralizer result is isolated as the precise needed
specialization of the published torsion-free hyperbolic-group theorem. -/
namespace RecurrenceFormal.CyclicPeripheral

open Equiv
variable {G : Type*} [Group G]

def Malnormal (A : Subgroup G) : Prop :=
  ∀ g : G, g ∉ A → ∀ a ∈ A, a ≠ 1 → g*a*g⁻¹ ∉ A

theorem character_zpow (χ : G →* Multiplicative ℤ) {t : G}
    (h : (χ t).toAdd = 1) (n : ℤ) : (χ (t^n)).toAdd = n := by
  simp [h]

theorem character_no_proper_power (χ : G →* Multiplicative ℤ)
    {t u : G} (h : (χ t).toAdd = 1) (n : ℤ) (e : t = u^n) :
    n = 1 ∨ n = -1 := by
  have h' := congrArg (fun x => (χ x).toAdd) e
  simp only [h, map_zpow, toAdd_zpow, zsmul_eq_mul] at h'
  exact Int.eq_one_or_neg_one_of_mul_eq_one h'.symm

theorem no_nonzero_power_is_one (χ : G →* Multiplicative ℤ) {t : G}
    (h : (χ t).toAdd = 1) {n : ℤ} (hn : n ≠ 0) : t^n ≠ 1 := by
  intro he
  have hh := character_zpow χ h n
  rw [he, map_one] at hh
  exact hn hh.symm

def centralizes (a x : G) : Prop := a * x = x * a

theorem malnormal_of_cyclic_centralizers (χ : G →* Multiplicative ℤ)
    (t : G) (ht : (χ t).toAdd = 1)
    (cyclic : ∀ n : ℤ, n ≠ 0 → ∃ u : G, ∀ g : G,
      centralizes g (t^n) ↔ g ∈ Subgroup.zpowers u) :
    Malnormal (Subgroup.zpowers t) := by
  intro g hg a ha ha₁ hb
  obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hb
  have hji : j = i := by
    calc j = (χ (t^j)).toAdd := (character_zpow χ ht j).symm
      _ = (χ (g*a*g⁻¹)).toAdd := congrArg (fun x => (χ x).toAdd) hj
      _ = i := by rw [← hi]; simp [map_mul, map_inv, character_zpow χ ht, ht, add_comm, add_left_comm]
  subst j
  have hne : i ≠ 0 := by
    intro e
    exact ha₁ (by simpa [e] using hi.symm)
  obtain ⟨u,hu⟩ := cyclic i hne
  have hgcomm : centralizes g (t^i) := by
    change g*t^i = t^i*g
    calc g*t^i = g*a := by rw [hi]
      _ = (g*a*g⁻¹)*g := by group
      _ = t^i*g := by rw [← hj]
  have htcomm : centralizes t (t^i) := (Commute.self_zpow _ _).eq
  have hgt := (hu g).mp hgcomm
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp ((hu t).mp htcomm)
  rcases character_no_proper_power χ ht m hm.symm with e | e
  · rw [e,zpow_one] at hm
    exact hg (hm ▸ hgt)
  · have hh : u = t⁻¹ := by rw [← hm,e,zpow_neg_one,inv_inv]
    rw [hh,Subgroup.zpowers_inv] at hgt
    exact hg hgt

/-- Conjugation by T restricts to an actual permutation of any normal
subgroup, without assuming T belongs to that subgroup. -/
def normalConj (N : Subgroup G) [N.Normal] (t : G) : Perm N where
  toFun a := ⟨t*a.val*t⁻¹, Subgroup.Normal.conj_mem inferInstance _ a.property _⟩
  invFun a := ⟨t⁻¹*a.val*(t⁻¹)⁻¹, Subgroup.Normal.conj_mem inferInstance _ a.property _⟩
  left_inv a := Subtype.ext (by simp; group)
  right_inv a := Subtype.ext (by simp; group)

theorem normalConj_pow (N : Subgroup G) [N.Normal] (t : G) (n : ℕ) (a : N) :
    ((normalConj N t ^ n) a).val = t^n*a.val*(t^n)⁻¹ := by
  induction n with
  | zero => simp [Perm.one_apply]
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply]
    change t * ((normalConj N t ^ n) a).val * t⁻¹ = _
    rw [ih,pow_succ']
    group

theorem finite_normal_trivial (t : G)
    (tInfinite : ∀ n : ℕ, 0 < n → t^n ≠ 1)
    (mal : Malnormal (Subgroup.zpowers t))
    (N : Subgroup G) [N.Normal] [Finite N] : N = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro x hx
  let a : N := ⟨x,hx⟩
  let n := orderOf (normalConj N t)
  have hn : 0<n := orderOf_pos _
  have hf : ((normalConj N t ^ n) a).val = x := by
    change ((normalConj N t ^ orderOf (normalConj N t)) a).val = x
    rw [pow_orderOf_eq_one, Perm.one_apply]
  rw [normalConj_pow] at hf
  have e : t^n*x = x*t^n := by
    have h := congrArg (fun z => z*t^n) hf
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h
  have hxA : x ∈ Subgroup.zpowers t := by
    by_contra hbad
    have htA : t^n ∈ Subgroup.zpowers t := (Subgroup.zpowers t).pow_mem (Subgroup.mem_zpowers t) _
    apply mal x hbad _ htA (tInfinite n hn)
    have eq : x*t^n*x⁻¹ = t^n := by rw [← e]; group
    rw [eq]
    exact htA
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp hxA
  have hfin : a ^ orderOf a = 1 := pow_orderOf_eq_one _
  have hfin' : x ^ orderOf a = 1 := congrArg Subtype.val hfin
  rw [← hj, ← zpow_natCast, ← zpow_mul] at hfin'
  have ho : 0 < orderOf a := orderOf_pos _
  have hpowZ (m : ℤ) (hm : m ≠ 0) : t^m ≠ 1 := by
    intro hh
    have hn : 0 < m.natAbs := by omega
    exact tInfinite _ hn (pow_natAbs_eq_one.mpr hh)
  have hj₀ : j = 0 := by
    by_contra h
    exact hpowZ _ (by exact mul_ne_zero h (by omega)) hfin'
  simpa [hj₀] using hj.symm

end RecurrenceFormal.CyclicPeripheral

#print axioms RecurrenceFormal.CyclicPeripheral.malnormal_of_cyclic_centralizers
#print axioms RecurrenceFormal.CyclicPeripheral.finite_normal_trivial
