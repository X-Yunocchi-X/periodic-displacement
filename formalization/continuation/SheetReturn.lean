import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! The donor-sheet return map after an identity-return schedule.
The cumulative prefix map gives a change of coordinates whose first coordinate
labels the resulting cycles and whose second coordinate is the sheet. -/
namespace RecurrenceFormal.SheetReturn

open Equiv

variable {E S : Type*}

/-- Express coordinates in each sheet after applying its prefix permutation. -/
def gauge (g : S → Perm E) : Perm (E × S) where
  toFun x := (g x.2 x.1, x.2)
  invFun x := ((g x.2).symm x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- Pure sheet advance, leaving the cycle label unchanged. -/
def vertical (t : Perm S) : Perm (E × S) :=
  (Equiv.refl E).prodCongr t

theorem vertical_pow (t : Perm S) (n : Nat) (x : E × S) :
    (vertical t ^ n) x = (x.1, (t ^ n) x.2) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply, ih, pow_succ, Perm.mul_apply]; rfl

/-- The transition obtained by changing coordinates around the sheet cycle.
A periodic table of prefix permutations includes the return-to-identity
condition when its entry at sheet zero is the identity. -/
def transition (t : Perm S) (g : S → Perm E) : Perm (E × S) :=
  gauge g * vertical t * (gauge g)⁻¹

theorem transition_apply (t : Perm S) (g : S → Perm E) (x : E × S) :
    transition t g x = (g (t x.2) ((g x.2)⁻¹ x.1), t x.2) := rfl

theorem transition_factors (t : Perm S) (g h : S → Perm E) (a : Perm E)
    (hprefix : ∀ s : S, g (t s) = a * h s * g s) (x : E × S) :
    transition t g x = (a (h x.2 x.1), t x.2) := by
  rw [transition_apply, hprefix, Perm.mul_apply, Perm.mul_apply, Perm.apply_inv_self]

theorem vertical_sameCycle [Finite S] [Finite E] (t : Perm S)
    (x y : E × S) :
    (vertical t).SameCycle x y ↔ x.1 = y.1 ∧ t.SameCycle x.2 y.2 := by
  constructor
  · intro h
    obtain ⟨n, he⟩ := h.exists_nat_pow_eq
    rw [vertical_pow] at he
    exact ⟨by simpa only using congrArg (fun z : E × S => z.1) he, ⟨(n : ℤ), by
      rw [zpow_natCast]
      exact congrArg Prod.snd he⟩⟩
  · rintro ⟨hfst, hsnd⟩
    obtain ⟨n, he⟩ := hsnd.exists_nat_pow_eq
    use (n : ℤ)
    rw [zpow_natCast, vertical_pow, he, hfst]

/-- If the sheet shift is a single cycle, two return states are on the
same donor-switched cycle exactly when their inverse-prefix labels agree. -/
theorem transition_sameCycle [Finite S] [Finite E] (t : Perm S) (g : S → Perm E)
    (hcycle : ∀ s u, t.SameCycle s u) (x y : E × S) :
    (transition t g).SameCycle x y ↔ (g x.2)⁻¹ x.1 = (g y.2)⁻¹ y.1 := by
  rw [transition, Perm.sameCycle_conj, vertical_sameCycle]
  change (_ ∧ t.SameCycle x.2 y.2) ↔ _
  exact and_iff_left (hcycle _ _)

/-- The chosen copies of a designated old portal give exactly one mark
on each new cycle. Reserved sheets retain unchosen copies. In particular,
this is the unique-mark hypothesis of the closing splice for the return
map; the realization by unmarked segments of the original action is separate. -/
theorem one_mark_per_return_cycle [Finite S] [Finite E] (t : Perm S)
    (g : S → Perm E) (hcycle : ∀ s u, t.SameCycle s u)
    (z : E) (pick : E → S) (hvisit : ∀ e, g (pick e) e = z) :
    let M : Set (E × S) := Set.range (fun e => (z, pick e))
    (∀ x, ∃ m ∈ M, (transition t g).SameCycle x m) ∧
      (∀ ⦃a b⦄, a ∈ M → b ∈ M → (transition t g).SameCycle a b → a = b) := by
  have hinv : ∀ e, (g (pick e))⁻¹ z = e := by
    intro e
    rw [← hvisit e, Perm.inv_apply_self]
  dsimp only
  constructor
  · intro x
    refine ⟨(z, pick ((g x.2)⁻¹ x.1)), ⟨_, rfl⟩, ?_⟩
    rw [transition_sameCycle _ _ hcycle]
    exact (hinv _).symm
  · intro a b ha hb hab
    obtain ⟨e, rfl⟩ := ha
    obtain ⟨f, rfl⟩ := hb
    rw [transition_sameCycle _ _ hcycle] at hab
    have hef : e = f := (hinv e).symm.trans (hab.trans (hinv f))
    rw [hef]

end RecurrenceFormal.SheetReturn

#print axioms RecurrenceFormal.SheetReturn.transition_factors
#print axioms RecurrenceFormal.SheetReturn.transition_sameCycle
#print axioms RecurrenceFormal.SheetReturn.one_mark_per_return_cycle
