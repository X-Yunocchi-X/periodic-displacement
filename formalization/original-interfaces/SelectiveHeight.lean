import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-! Finite, coset-indexed height witnesses and the selective height step.
'RelativeWitness' uses infinite NONPARABOLIC intersections, as in
Groves–Manning, Quasiconvexity and Dehn Filling, Definition 7.1.
The theorem about the change of relative witnesses under filling is a
separate argument in that paper (Theorem 7.15); this module does not
postulate it and does not construct a suitable filling. -/
namespace RecurrenceFormal.SelectiveHeight

variable {G : Type*} [Group G]

def sameCoset (H : Subgroup G) (g h : G) : Prop := g⁻¹ * h ∈ H

theorem sameCoset_mk (H : Subgroup G) (g h : G) :
    sameCoset H g h ↔
      (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk h := by
  exact QuotientGroup.eq.symm

def inConj (H : Subgroup G) (g : G) : Set G := {x | g⁻¹ * x * g ∈ H}

theorem inConj_congr {H : Subgroup G} {g h : G} (hgh : sameCoset H g h) :
    inConj H g = inConj H h := by
  ext x
  change g⁻¹ * x * g ∈ H ↔ h⁻¹ * x * h ∈ H
  have hh : (g⁻¹ * h : G) ∈ H := hgh
  have ihh : (h⁻¹ * g : G) ∈ H := by simpa using H.inv_mem hh
  constructor
  · intro hx
    have hconj : h⁻¹ * x * h = (h⁻¹ * g) * (g⁻¹ * x * g) * (g⁻¹ * h) := by group
    rw [hconj]
    exact H.mul_mem (H.mul_mem ihh hx) hh
  · intro hx
    have hconj : g⁻¹ * x * g = (g⁻¹ * h) * (h⁻¹ * x * h) * (h⁻¹ * g) := by group
    rw [hconj]
    exact H.mul_mem (H.mul_mem hh hx) ihh

structure Placement (H : Subgroup G) (n : ℕ) where
  rep : Fin n → G
  separated : Function.Injective (fun i => (QuotientGroup.mk (rep i) : G ⧸ H))

def meet {H : Subgroup G} {n : ℕ} (p : Placement H n) : Set G :=
  {x | ∀ i, x ∈ inConj H (p.rep i)}

def OrdinaryWitness (H : Subgroup G) (n : ℕ) : Prop :=
  ∃ p : Placement H n, (meet p).Infinite

def nonparabolic (family : Set (Subgroup G)) (S : Set G) : Prop :=
  ∀ P ∈ family, ∀ g : G, ¬ S ⊆ inConj P g

def RelativeWitness (H : Subgroup G) (family : Set (Subgroup G)) (n : ℕ) : Prop :=
  ∃ p : Placement H n, (meet p).Infinite ∧ nonparabolic family (meet p)

def append {H : Subgroup G} {n : ℕ} (p : Placement H n) (g : G)
    (fresh : ∀ i, ¬ sameCoset H (p.rep i) g) : Placement H (n+1) where
  rep := Fin.snoc p.rep g
  separated := by
    intro a b
    refine Fin.lastCases ?_ (fun i => ?_) a
    · refine Fin.lastCases (fun _ => rfl) (fun j e => ?_) b
      have h := fresh j
      rw [sameCoset_mk] at h
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at e
      exact False.elim (h e.symm)
    · refine Fin.lastCases (fun e => ?_) (fun j e => ?_) b
      · have h := fresh i
        rw [sameCoset_mk] at h
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at e
        exact False.elim (h e)
      · simp only [Fin.snoc_castSucc] at e
        exact congrArg Fin.castSucc (p.separated e)

theorem meet_append {H : Subgroup G} {n : ℕ} (p : Placement H n) (g : G)
    (h : ∀ i, ¬ sameCoset H (p.rep i) g) : meet (append p g h) = meet p ∩ inConj H g := by
  ext x
  change (∀ i, x ∈ inConj H (Fin.snoc (α := fun _ => G) p.rep g i)) ↔
    (∀ i, x ∈ inConj H (p.rep i)) ∧ x ∈ inConj H g
  constructor
  · intro hx
    exact ⟨fun i => by simpa using hx i.castSucc, by simpa using hx (Fin.last n)⟩
  · rintro ⟨hx,hg⟩ i
    exact Fin.lastCases (by simpa using hg) (fun j => by simpa using hx j) i

/-- Maximal-height intersections are minimal among infinite intersections
of conjugates: if a strictly smaller infinite meet existed, it would supply
one more distinct coset and contradict the maximality bound. -/
theorem maximal_meet_is_minimal {H : Subgroup G} {n m : ℕ}
    (p : Placement H n) (q : Placement H m)
    (hmax : ¬ OrdinaryWitness H (n+1))
    (hinf : (meet q).Infinite) (hsub : meet q ⊆ meet p) :
    meet p = meet q := by
  apply Set.Subset.antisymm _ hsub
  have hused (j : Fin m) : ∃ i, sameCoset H (p.rep i) (q.rep j) := by
    by_contra! hfresh
    apply hmax
    refine ⟨append p (q.rep j) hfresh, ?_⟩
    rw [meet_append]
    apply hinf.mono
    intro x hx
    exact ⟨hsub hx, hx j⟩
  intro x hx j
  obtain ⟨i, hi⟩ := hused j
  rw [← inConj_congr hi]
  exact hx i

def AvoidsInfinite (H : Subgroup G) (family : Set (Subgroup G)) : Prop :=
  ∀ P ∈ family, ∀ g : G, (H.carrier ∩ inConj P g).Finite

/-- This is the elementary equality-of-witnesses argument AFTER excluding
infinite peripheral intersections; it is not a hypothesis of peripherally
finite filling or the relative-height theorem. The intersection must use
at least one coset. -/
theorem relative_of_ordinary {H : Subgroup G} {family : Set (Subgroup G)}
    {n : ℕ} (hn : 0 < n) (avoid : AvoidsInfinite H family)
    (hw : OrdinaryWitness H n) : RelativeWitness H family n := by
  obtain ⟨p,hp⟩ := hw
  refine ⟨p,hp,?_⟩
  intro P hP g parabolic
  let i : Fin n := ⟨0,hn⟩
  let a := p.rep i
  let f : G → G := fun x => a⁻¹ * x * a
  have fi : Function.Injective f := by
    intro x y e
    exact mul_left_cancel (mul_right_cancel e)
  have hp' : (f '' meet p).Infinite := hp.image fi.injOn
  have hsub : f '' meet p ⊆ H.carrier ∩ inConj P (a⁻¹*g) := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hx i,?_⟩
    have he : (a⁻¹*g)⁻¹ * f x * (a⁻¹*g) = g⁻¹*x*g := by dsimp [f]; group
    change (a⁻¹*g)⁻¹ * f x * (a⁻¹*g) ∈ P
    rw [he]
    exact parabolic hx
  exact hp' ((avoid P hP (a⁻¹*g)).subset hsub)

variable {K : Type*} [Group K]

/-- Apply the exact direction of relative-witness monotonicity to the
ordinary height n. The old maximum intersections lie in core peripherals;
the new group avoids infinite peripheral intersections. Then no ordinary
n-witness survives. Each premise has a separate mathematical source. -/
theorem strict_drop_from_selective_step
    {H : Subgroup G} {old : Set (Subgroup G)}
    {J : Subgroup K} {new : Set (Subgroup K)}
    {n : ℕ} (hn : 0 < n)
    (oldMaximumParabolic : ∀ p : Placement H n, (meet p).Infinite →
      ∃ P ∈ old, ∃ g : G, meet p ⊆ inConj P g)
    (relativeMonotoneAtN : RelativeWitness J new n → RelativeWitness H old n)
    (noNew : AvoidsInfinite J new) : ¬ OrdinaryWitness J n := by
  intro hnw
  obtain ⟨p,hp,hrel⟩ := relativeMonotoneAtN (relative_of_ordinary hn noNew hnw)
  obtain ⟨P,hP,g,hs⟩ := oldMaximumParabolic p hp
  exact hrel P hP g hs

end RecurrenceFormal.SelectiveHeight

#print axioms RecurrenceFormal.SelectiveHeight.maximal_meet_is_minimal
#print axioms RecurrenceFormal.SelectiveHeight.relative_of_ordinary
#print axioms RecurrenceFormal.SelectiveHeight.strict_drop_from_selective_step
