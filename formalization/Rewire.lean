import Mathlib.Logic.Equiv.Basic

/-! Path-composition component of the local switch. The theorem explicitly
requires the geometric/slot compatibility square for each indexed high arc. -/
namespace RecurrenceFormal.Rewire

variable {X : Type*}

structure Arc (X : Type*) where
  enter : X ≃ X
  exit : X ≃ X
  oldPath : X → X
  newPath : X → X

def Compatible (a : Arc X) : Prop :=
  ∀ x, a.newPath (a.enter x) = a.exit (a.oldPath x)

def switched (a : Arc X) (x : X) : X :=
  a.exit.symm (a.newPath (a.enter x))

/-- Switching a matched high arc gives the original endpoint on its low sides. -/
theorem switched_eq (a : Arc X) (h : Compatible a) (x : X) :
    switched a x = a.oldPath x := by
  unfold switched
  rw [h, a.exit.symm_apply_apply]

/-- A chronological path; low arcs can be represented by identity matching. -/
def trace (arcs : List (Arc X)) (x : X) : X :=
  match arcs with
  | [] => x
  | a :: as => trace as (a.oldPath x)

def traceSwitched (arcs : List (Arc X)) (x : X) : X :=
  match arcs with
  | [] => x
  | a :: as => traceSwitched as (switched a x)

/-- There is no upper bound on the number of indexed pairs in a relator. -/
theorem traceSwitched_eq (arcs : List (Arc X))
    (hc : ∀ a ∈ arcs, Compatible a) (x : X) :
    traceSwitched arcs x = trace arcs x := by
  induction arcs generalizing x with
  | nil => rfl
  | cons a tail ih =>
    simp only [traceSwitched, trace]
    rw [switched_eq a (hc a (by simp))]
    exact ih (fun b hb => hc b (by simp [hb])) _

theorem relation_after_rewire (arcs : List (Arc X))
    (hc : ∀ a ∈ arcs, Compatible a) (h : ∀ x, trace arcs x = x) (x : X) :
    traceSwitched arcs x = x :=
  (traceSwitched_eq arcs hc x).trans (h x)

/-- A different type of start (inside the matched high arc) is valid if its
start label is transported by the matching equivalence. -/
theorem transported_starts {orig new : X → X} (matchStart : X ≃ X)
    (hc : ∀ x, new (matchStart x) = matchStart (orig x))
    (h : ∀ x, orig x = x) : ∀ y, new y = y := by
  intro y
  obtain ⟨x, rfl⟩ := matchStart.surjective y
  rw [hc, h]

end RecurrenceFormal.Rewire

#print axioms RecurrenceFormal.Rewire.relation_after_rewire
#print axioms RecurrenceFormal.Rewire.transported_starts

