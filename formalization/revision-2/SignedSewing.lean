import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! AC06: rewiring actual generator permutations and verifying signed relators
at every start. A slot is indexed by its position in the relator, so taking the
same physical arrow twice imposes two distinct slot checks. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {X G : Type*}

def Preserves (e : Perm X) (A : Set X) : Prop := ∀ x, e x ∈ A ↔ x ∈ A

noncomputable def restrictPerm (e : Perm X) (A : Set X) (h : Preserves e A) : Perm X := by
  classical
  refine ⟨fun x => if x ∈ A then e x else x,
    fun x => if x ∈ A then e.symm x else x, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ A
    · have he : e x ∈ A := (h x).2 hx
      simp [hx, he]
    · simp [hx]
  · intro x
    by_cases hx : x ∈ A
    · have he : e.symm x ∈ A := (h (e.symm x)).1 (by simpa only [apply_symm_apply] using hx)
      simp [hx, he]
    · simp [hx]

theorem restrict_mem (e : Perm X) (A : Set X) (h : Preserves e A)
    {x : X} (hx : x ∈ A) : restrictPerm e A h x = e x := by
  classical
  simp [restrictPerm, hx]

theorem restrict_not_mem (e : Perm X) (A : Set X) (h : Preserves e A)
    {x : X} (hx : x ∉ A) : restrictPerm e A h x = x := by
  classical
  simp [restrictPerm, hx]

structure Marking (G X : Type*) where
  original : G → Perm X
  matching : G → Perm X
  highTarget : G → Set X
  highSource : G → Set X
  targetPres : ∀ g, Preserves (matching g) (highTarget g)
  sourcePres : ∀ g, Preserves (matching g) (highSource g)
  separated : ∀ g x, x ∈ highTarget g → x ∉ highSource g

noncomputable def Marking.update (m : Marking G X) (g : G) : Perm X :=
  m.original g * restrictPerm (m.matching g) (m.highTarget g) (m.targetPres g) *
    (restrictPerm (m.matching g) (m.highSource g) (m.sourcePres g))⁻¹

theorem Marking.fix_unmarked (m : Marking G X) (g : G) (x : X)
    (ha : x ∉ m.highTarget g) (hb : x ∉ m.highSource g) :
    m.update g x = m.original g x := by
  have hh := restrict_not_mem (m.matching g) (m.highSource g) (m.sourcePres g) hb
  have hi : (restrictPerm (m.matching g) (m.highSource g) (m.sourcePres g)).symm x = x :=
    (Equiv.symm_apply_eq _).mpr hh.symm
  simp only [Marking.update, Perm.mul_apply]
  change m.original g (restrictPerm (m.matching g) (m.highTarget g) (m.targetPres g)
      ((restrictPerm (m.matching g) (m.highSource g) (m.sourcePres g)).symm x)) = _
  rw [hi, restrict_not_mem _ _ _ ha]

theorem Marking.switch_target (m : Marking G X) (g : G) (x : X)
    (h : x ∈ m.highTarget g) :
    m.update g x = m.original g (m.matching g x) := by
  have hh := restrict_not_mem (m.matching g) (m.highSource g) (m.sourcePres g)
    (m.separated g x h)
  have hi : (restrictPerm (m.matching g) (m.highSource g) (m.sourcePres g)).symm x = x :=
    (Equiv.symm_apply_eq _).mpr hh.symm
  simp only [Marking.update, Perm.mul_apply]
  change m.original g (restrictPerm (m.matching g) (m.highTarget g) (m.targetPres g)
      ((restrictPerm (m.matching g) (m.highSource g) (m.sourcePres g)).symm x)) = _
  rw [hi, restrict_mem _ _ _ h]

theorem Marking.switch_source (m : Marking G X) (g : G) (x : X)
    (h : x ∈ m.highSource g) :
    m.update g (m.matching g x) = m.original g x := by
  have hh := restrict_mem (m.matching g) (m.highSource g) (m.sourcePres g) h
  have ha : x ∉ m.highTarget g := fun hx => m.separated g x hx h
  simp only [Marking.update, Perm.mul_apply]
  change m.original g (restrictPerm (m.matching g) (m.highTarget g) (m.targetPres g)
      ((restrictPerm (m.matching g) (m.highSource g) (m.sourcePres g)).symm (m.matching g x))) = _
  rw [← hh, symm_apply_apply, restrict_not_mem _ _ _ ha]

inductive Letter (G : Type*)
  | pos (g : G)
  | neg (g : G)

def Letter.generator : Letter G → G
  | .pos g => g
  | .neg g => g

def signed {H : Type*} [Group H] (p : G → H) : Letter G → H
  | .pos g => p g
  | .neg g => (p g)⁻¹

/-- Fits refers only to old arrows, marked source sets, and the matching.
Its six constructors exhaust the two directions of the three edge types. -/
inductive Fits (m : Marking G X) : Letter G → X → X → Prop
  | unmarkedPos (g : G) (x : X) (ha : x ∉ m.highTarget g) (hb : x ∉ m.highSource g) :
      Fits m (.pos g) x (m.original g x)
  | unmarkedNeg (g : G) (x : X) (ha : x ∉ m.highTarget g) (hb : x ∉ m.highSource g) :
      Fits m (.neg g) (m.original g x) x
  | targetPos (g : G) (x : X) (ha : x ∈ m.highTarget g) :
      Fits m (.pos g) x (m.original g (m.matching g x))
  | targetNeg (g : G) (x : X) (ha : x ∈ m.highTarget g) :
      Fits m (.neg g) (m.original g (m.matching g x)) x
  | sourcePos (g : G) (x : X) (hb : x ∈ m.highSource g) :
      Fits m (.pos g) (m.matching g x) (m.original g x)
  | sourceNeg (g : G) (x : X) (hb : x ∈ m.highSource g) :
      Fits m (.neg g) (m.original g x) (m.matching g x)

theorem Fits.step {m : Marking G X} {l : Letter G} {x y : X}
    (h : Fits m l x y) : signed m.update l x = y := by
  cases h with
  | unmarkedPos g x ha hb => exact m.fix_unmarked g x ha hb
  | unmarkedNeg g x ha hb => exact (Equiv.symm_apply_eq (m.update g)).mpr (m.fix_unmarked g _ ha hb).symm
  | targetPos g x ha => exact m.switch_target g x ha
  | targetNeg g x ha => exact (Equiv.symm_apply_eq (m.update g)).mpr (m.switch_target g _ ha).symm
  | sourcePos g x hb => exact m.switch_source g x hb
  | sourceNeg g x hb => exact (Equiv.symm_apply_eq (m.update g)).mpr (m.switch_source g _ hb).symm

/-- Chronological runPrefix: generator i acts after the preceding runPrefix. -/
def runPrefix {H : Type*} [Group H] (p : G → H) (w : Nat → Letter G) : Nat → H
  | 0 => 1
  | i+1 => signed p (w i) * runPrefix p w i

def arrowSource (p : G → Perm X) : Letter G → X → X
  | .pos _ => id
  | .neg g => (p g).symm

theorem arrowSource_injective (p : G → Perm X) (l : Letter G) :
    Function.Injective (arrowSource p l) := by
  cases l with
  | pos _ => exact fun _ _ h => h
  | neg g => exact (p g).symm.injective

def sourceAt (p : G → Perm X) (w : Nat → Letter G) (i : Nat) (x : X) : X :=
  arrowSource p (w i) (runPrefix p w i x)

theorem sourceAt_injective (p : G → Perm X) (w : Nat → Letter G) (i : Nat) :
    Function.Injective (sourceAt p w i) :=
  (arrowSource_injective p (w i)).comp (runPrefix p w i).injective

/-- All fields concern only the old signed action. The range of matched
high corners and the entry slot encode the actual high-arc correspondence.
No bijectivity of the transported start is assumed. -/
structure Chart (m : Marking G X) (w : Nat → Letter G) (n : Nat) where
  high : Nat → Set X
  matched : Nat → X → X
  entry : Nat → X → Nat
  staysHigh : ∀ i x, x ∈ high i → matched i x ∈ high i
  entryPres : ∀ i x, x ∈ high i → entry i (matched i x) = entry i x
  entryArrow : ∀ i x, x ∈ high i →
    sourceAt m.original w (entry i x) (matched i x) =
      m.matching (w (entry i x)).generator (sourceAt m.original w (entry i x) x)
  closedHigh : high n = high 0
  closedMatch : ∀ x, x ∈ high 0 → matched n x = matched 0 x

noncomputable def Chart.transport {m : Marking G X} {w : Nat → Letter G} {n : Nat}
    (c : Chart m w n) (i : Nat) (x : X) : X := by
  classical
  exact if x ∈ c.high i then c.matched i x else x

theorem Chart.matched_injective {m : Marking G X} {w : Nat → Letter G} {n : Nat}
    (c : Chart m w n) (i : Nat) : Set.InjOn (c.matched i) (c.high i) := by
  intro x hx y hy hxy
  have hEntry : c.entry i x = c.entry i y := by
    rw [← c.entryPres i x hx, ← c.entryPres i y hy, hxy]
  have h1 := c.entryArrow i x hx
  have h2 := c.entryArrow i y hy
  rw [hEntry, hxy, h2] at h1
  exact (sourceAt_injective m.original w (c.entry i y))
    ((m.matching (w (c.entry i y)).generator).injective h1.symm)

theorem Chart.transport_injective {m : Marking G X} {w : Nat → Letter G} {n : Nat}
    (c : Chart m w n) (i : Nat) : Function.Injective (c.transport i) := by
  classical
  intro x y h
  by_cases hx : x ∈ c.high i <;> by_cases hy : y ∈ c.high i
  · exact c.matched_injective i hx hy (by simpa [Chart.transport, hx, hy] using h)
  · have e : c.matched i x = y := by simpa [Chart.transport, hx, hy] using h
    exact (hy (e ▸ c.staysHigh i x hx)).elim
  · have e : x = c.matched i y := by simpa [Chart.transport, hx, hy] using h
    exact (hx (e.symm ▸ c.staysHigh i y hy)).elim
  · simpa [Chart.transport, hx, hy] using h

theorem Chart.transport_closed {m : Marking G X} {w : Nat → Letter G} {n : Nat}
    (c : Chart m w n) (x : X) : c.transport n x = c.transport 0 x := by
  classical
  by_cases hx : x ∈ c.high 0
  · simp [Chart.transport, c.closedHigh, hx, c.closedMatch x hx]
  · simp [Chart.transport, c.closedHigh, hx]

/-- Actual global signed relator after simultaneous switching. The local
checks identify each consecutive pair using only old arrows. No condition
requires distinct arrows across different slots or a whole-cell match. -/
theorem signed_relator {m : Marking G X} [Finite X] {w : Nat → Letter G} {n : Nat}
    (c : Chart m w n)
    (hold : runPrefix m.original w n = 1)
    (hslots : ∀ i < n, ∀ x,
      Fits m (w i) (runPrefix m.original w i (c.transport i x))
        (runPrefix m.original w (i+1) (c.transport (i+1) x))) :
    runPrefix m.update w n = 1 := by
  have path (i : Nat) (hi : i ≤ n) (x : X) :
      runPrefix m.update w i (c.transport 0 x) =
        runPrefix m.original w i (c.transport i x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [runPrefix, Perm.mul_apply]
      rw [ih (by omega)]
      exact (hslots i (by omega) x).step
  ext y
  obtain ⟨x,rfl⟩ := Finite.surjective_of_injective (c.transport_injective 0) y
  simpa only [hold, Perm.one_apply, c.transport_closed] using path n le_rfl x

def freeWord (w : Nat → Letter G) (n : Nat) : FreeGroup G := runPrefix FreeGroup.of w n

theorem eval_freeWord {H : Type*} [Group H] (p : G → H) (w : Nat → Letter G) (n : Nat) :
    FreeGroup.lift p (freeWord w n) = runPrefix p w n := by
  induction n with
  | zero => simp [freeWord, runPrefix]
  | succ n ih =>
      have h : FreeGroup.lift p (signed FreeGroup.of (w n)) = signed p (w n) := by
        cases w n <;> simp [signed]
      change FreeGroup.lift p (signed FreeGroup.of (w n) * freeWord w n) =
        signed p (w n) * runPrefix p w n
      rw [map_mul, h, ih]

/-- The output is a genuine action of the identical presented group. -/
noncomputable def rewiredRepresentation {D : Type*} [Finite X] (m : Marking G X)
    (w : D → Nat → Letter G) (n : D → Nat) (c : ∀ d, Chart m (w d) (n d))
    (hold : ∀ d, runPrefix m.original (w d) (n d) = 1)
    (hslots : ∀ d, ∀ i < n d, ∀ x,
      Fits m (w d i) (runPrefix m.original (w d) i ((c d).transport i x))
        (runPrefix m.original (w d) (i+1) ((c d).transport (i+1) x))) :
    PresentedGroup (Set.range (fun d => freeWord (w d) (n d))) →* Perm X :=
  PresentedGroup.toGroup (f := m.update) (by
    intro r hr
    rcases hr with ⟨d,rfl⟩
    rw [eval_freeWord]
    exact signed_relator (c d) (hold d) (hslots d))

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.signed_relator
#print axioms RecurrenceFormal.SignedSewing.rewiredRepresentation
