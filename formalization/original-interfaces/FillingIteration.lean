import SelectiveHeight

/-! The well-founded part of selective filling. The source construction
must provide each eligible stage and its narrow filling hypotheses; the
iteration derives the next ordinary height bound, rather than accepting
an asserted strict-height-decrease premise. -/
namespace RecurrenceFormal.FillingIteration

open SelectiveHeight

variable {G : Type*} [Group G]

theorem ordinary_one_of_infinite (H : Subgroup G) (h : H.carrier.Infinite) :
    OrdinaryWitness H 1 := by
  let p : Placement H 1 := ⟨fun _ => 1, by
    intro a b _
    apply Fin.ext
    have ha := a.isLt
    have hb := b.isLt
    omega⟩
  refine ⟨p,?_⟩
  apply h.mono
  intro x hx i
  simpa [p,inConj] using hx

theorem finite_of_no_ordinary_one (H : Subgroup G) (h : ¬ OrdinaryWitness H 1) :
    H.carrier.Finite := by
  by_contra hn
  exact h (ordinary_one_of_infinite H hn)

/-- Data used when a fixed set of outside elements is preserved under
successive quotient maps. This uses actual subgroup images. -/
theorem comp_keeps_outside {K V : Type*} [Group K] [Group V]
    (H : Subgroup G) (a : G) (f : G →* K) (q : K →* V)
    (new : q (f a) ∉ (H.map f).map q) : (q.comp f) a ∉ H.map (q.comp f) := by
  simpa only [MonoidHom.comp_apply, Subgroup.map_map] using new

/-- Nonidentity of a designated element can be checked stage by stage,
as can injectivity on the distinguished peripheral. -/
theorem comp_peripheral_injective {K V : Type*} [Group K] [Group V]
    (A : Subgroup G) (f : G →* K) (q : K →* V)
    (hf : Set.InjOn f A.carrier) (hq : Set.InjOn q (A.map f).carrier) :
    Set.InjOn (q.comp f) A.carrier := by
  intro x hx y hy e
  apply hf hx hy
  exact hq (Subgroup.mem_map_of_mem f hx) (Subgroup.mem_map_of_mem f hy) e

universe u v
variable {State : Type u}
variable (Grp : State → Type v) (grp : ∀ s, Group (Grp s))
local instance stateGroup (s : State) : Group (Grp s) := grp s

variable (H : ∀ s, Subgroup (Grp s)) (Reach : State → State → Prop)
variable (ok : State → Prop)

structure StepEvidence (s s' : State) (n : ℕ) where
  oldPeripherals : Set (Subgroup (Grp s))
  newPeripherals : Set (Subgroup (Grp s'))
  oldMaxParabolic : ∀ p : Placement (H s) n, (meet p).Infinite →
    ∃ P ∈ oldPeripherals, ∃ g, meet p ⊆ inConj P g
  monotoneRelative : RelativeWitness (H s') newPeripherals n →
    RelativeWitness (H s) oldPeripherals n
  noNewInfinite : AvoidsInfinite (H s') newPeripherals

/-- A finite-stage proof: at each nonterminal stage separately furnish a
new quotient preserving the stage invariant, the relative-witness monotonicity
from the filling theorem, and the two verified parabolic conditions.
Height strictly drops by the earlier substantive theorem. -/
theorem finite_after_bounded_stages
    (stay : ∀ s, Reach s s)
    (trans : ∀ {s s' s''}, Reach s s' → Reach s' s'' → Reach s s'')
    (step : ∀ s n, 0 < n → ok s → ¬ OrdinaryWitness (H s) (n+1) →
      (H s).carrier.Infinite →
      ∃ s', Reach s s' ∧ ok s' ∧ Nonempty (StepEvidence Grp grp H s s' n))
    (s : State) (n : ℕ) (hs : ok s) (hmax : ¬ OrdinaryWitness (H s) (n+1)) :
    ∃ f, Reach s f ∧ ok f ∧ (H f).carrier.Finite := by
  induction n generalizing s with
  | zero => exact ⟨s, stay s, hs, finite_of_no_ordinary_one _ hmax⟩
  | succ n ih =>
    by_cases hf : (H s).carrier.Finite
    · exact ⟨s, stay s, hs, hf⟩
    · obtain ⟨next,hreach,hgood,⟨ev⟩⟩ := step s (n+1) (Nat.succ_pos n) hs hmax hf
      have hdrop := strict_drop_from_selective_step (Nat.succ_pos n)
        ev.oldMaxParabolic ev.monotoneRelative ev.noNewInfinite
      obtain ⟨final,hrest,hfin,hH⟩ := ih next hgood hdrop
      exact ⟨final,trans hreach hrest,hfin,hH⟩

end RecurrenceFormal.FillingIteration

#print axioms RecurrenceFormal.FillingIteration.finite_of_no_ordinary_one
#print axioms RecurrenceFormal.FillingIteration.finite_after_bounded_stages
