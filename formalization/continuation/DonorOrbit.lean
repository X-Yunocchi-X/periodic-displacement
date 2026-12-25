import SheetReturn
import ReturnMap
import FinalSplice

/-! Combine first return, donor sheet movement and the final target rotation.
The hypotheses here describe the effect of the indexed donor switches on
the distinguished permutation; they do not claim that the other
generators or relators allow these switches. -/
namespace RecurrenceFormal.DonorOrbit

open Equiv
open SheetReturn ReturnMap FinalSplice

variable {X S : Type*} [Finite X] [Finite S] {M : Set X}
variable {p : Perm X} {t : Perm S} {q : Perm (X × S)} {h : S → Perm M}

def sheetMarks (M : Set X) : Set (X × S) := { y | y.1 ∈ M }

def sectionEquiv : M × S ≃ sheetMarks (S := S) M where
  toFun y := ⟨(y.1.val, y.2), y.1.property⟩
  invFun y := (⟨y.val.1, y.property⟩, y.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

structure Dynamics (p : Perm X) (t : Perm S) (q : Perm (X × S)) (h : S → Perm M) where
  unchanged : ∀ x ∉ M, ∀ s, q (x, s) = (p x, s)
  marked : ∀ (a : M) (s : S), q (a.val, s) = (p (h s a).val, t s)

omit [Finite X] [Finite S] in
theorem walk_unchanged (D : Dynamics p t q h) (x : X) (s : S) (i : ℕ)
    (hstay : ∀ j < i, (p ^ j) x ∉ M) :
    (q ^ i) (x, s) = ((p ^ i) x, s) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply, ih (fun j hj => hstay j (Nat.lt_succ_of_lt hj))]
    rw [D.unchanged _ (hstay i (Nat.lt_succ_self _)), pow_succ', Perm.mul_apply]

omit [Finite S] in
theorem travel_segment (D : Dynamics p t q h) (a : M) (s : S)
    (j : ℕ) (hj : 0 < j) (hbound : j ≤ firstLen (p := p) (h s a)) :
    (q ^ j) (a.val, s) = ((p ^ j) (h s a).val, t s) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
  rw [pow_succ, Perm.mul_apply, D.marked]
  rw [walk_unchanged D (p (h s a).val) (t s) i]
  · rw [pow_succ, Perm.mul_apply]
  · intro j hj
    rw [← Perm.mul_apply, ← pow_succ]
    exact firstLen_min (p := p) (h s a) (Nat.succ_pos _) (lt_of_lt_of_le (Nat.succ_lt_succ hj) hbound)

omit [Finite S] in
noncomputable def realize_firstReturn (D : Dynamics p t q h) (g : S → Perm M)
    (hpref : ∀ s, g (t s) = ofSection p M * h s * g s) :
    FirstReturn q (sectionEquiv.permCongr (transition t g)) where
  len x := firstLen (p := p) (h x.val.2 (sectionEquiv.symm x).1)
  pos x := (firstLen_spec (p := p) (h x.val.2 (sectionEquiv.symm x).1)).1
  step x := by
    obtain ⟨⟨a, s⟩, rfl⟩ := sectionEquiv.surjective x
    change (q ^ firstLen (p := p) (h s a)) (a.val, s) =
      (sectionEquiv (transition t g (a, s))).val
    rw [transition_factors t g h (ofSection p M) hpref]
    rw [travel_segment D a s _ (firstLen_spec (p := p) (h s a)).1 le_rfl]
    rfl
  first x j hj hlt := by
    obtain ⟨⟨a, s⟩, rfl⟩ := sectionEquiv.surjective x
    change j < firstLen (p := p) (h s a) at hlt
    change (q ^ j) (a.val, s) ∉ sheetMarks M
    rw [travel_segment D a s _ hj (Nat.le_of_lt hlt)]
    exact firstLen_min (p := p) (h s a) hj hlt

omit [Finite X] [Finite S] in
theorem meet_mark (D : Dynamics p t q h) (n : ℕ) (x : X) (s : S)
    (hhit : (p ^ n) x ∈ M) :
    ∃ u : sheetMarks (S := S) M, q.SameCycle (x, s) u.val := by
  induction n generalizing x with
  | zero =>
    have hx : x ∈ M := by simpa using hhit
    exact ⟨⟨(x, s), hx⟩, .rfl⟩
  | succ n ih =>
    by_cases hx : x ∈ M
    · exact ⟨⟨(x, s), hx⟩, .rfl⟩
    · rw [pow_succ, Perm.mul_apply] at hhit
      obtain ⟨u, hu⟩ := ih (p x) hhit
      rw [← D.unchanged x hx s] at hu
      exact ⟨u, Perm.sameCycle_apply_left.mp hu⟩

omit [Finite X] [Finite S] in
theorem sameCycle_congr {A B : Type*} (e : A ≃ B) (r : Perm A) (a b : A) :
    (e.permCongr r).SameCycle (e a) (e b) ↔ r.SameCycle a b := by
  let φ : Perm A →* Perm B := {
    toFun := e.permCongr
    map_one' := by ext x; simp
    map_mul' f g := by ext x; simp }
  change (∃ i : ℤ, (φ r ^ i) (e a) = e b) ↔ _
  simp only [Perm.SameCycle, ← map_zpow]
  change (∃ i : ℤ, e ((r ^ i) (e.symm (e a))) = e b) ↔ _
  simp

/-- The routed return map and the selected protected-sheet copies yield an
actual target rotation of the full distinguished permutation which
leaves all other distinguished arrows fixed and has a single orbit.
This theorem does not assert that the rotation preserves other relators. -/
theorem finish_rotation (D : Dynamics p t q h) (g : S → Perm M)
    (hpref : ∀ s, g (t s) = ofSection p M * h s * g s)
    (ht : ∀ s u, t.SameCycle s u)
    (hcover : ∀ x : X, ∃ a : M, p.SameCycle x a.val)
    (z : M) (pick : M → S) (hvisit : ∀ a, g (pick a) a = z) :
    ∃ Q : Perm (X × S),
      (∀ x y, Q.SameCycle x y) ∧
      ∀ x ∉ Set.range (fun a => (z.val, pick a)), Q x = q x := by
  let V : Set (X × S) := Set.range (fun a => (z.val, pick a))
  let U : Set (sheetMarks (S := S) M) := Set.range (fun a => sectionEquiv (z, pick a))
  have hVU : V = Subtype.val '' U := by
    ext w
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨sectionEquiv (z, pick a), ⟨a, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  have hh : ∀ x : X × S, ∃ a : sheetMarks (S := S) M, q.SameCycle x a.val := by
    rintro ⟨x, s⟩
    obtain ⟨a, ha⟩ := hcover x
    obtain ⟨n, hn⟩ := ha.exists_nat_pow_eq
    exact meet_mark D n x s (hn ▸ a.property : (p ^ n) x ∈ M)
  obtain ⟨hm, hmu⟩ := one_mark_per_return_cycle t g ht z pick hvisit
  have h1 : ∀ a : sheetMarks (S := S) M, ∃ m ∈ U,
      (sectionEquiv.permCongr (transition t g)).SameCycle a m := by
    intro a
    obtain ⟨x, rfl⟩ := sectionEquiv.surjective a
    obtain ⟨m, ⟨j, rfl⟩, hxm⟩ := hm x
    exact ⟨_, ⟨j, rfl⟩, (sameCycle_congr sectionEquiv (transition t g) _ _).mpr hxm⟩
  have h2 : ∀ ⦃a b⦄, a ∈ U → b ∈ U →
      (sectionEquiv.permCongr (transition t g)).SameCycle a b → a = b := by
    intro a b ha hb hab
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact congrArg sectionEquiv (hmu ⟨i, rfl⟩ ⟨j, rfl⟩
      ((sameCycle_congr sectionEquiv (transition t g) _ _).mp hab))
  obtain ⟨hA, hB⟩ := transfer_mark_selection (realize_firstReturn D g hpref) hh U h1 h2
  rw [← hVU] at hA hB
  obtain ⟨R, hR, hfix⟩ := V.toFinite.countable.exists_cycleOn
  have hfix' : ∀ a ∉ V, R a = a := by
    intro a ha
    by_contra! hn
    exact ha (hfix hn)
  exact ⟨q * R, rotate_targets_single_orbit hA (fun ha hb hcycle => hB ha hb hcycle)
    (fun _ ha => hR.apply_mem_iff.mpr ha) hfix' (fun ha hb => hR.2 ha hb),
    fun _ hx => rotate_targets_unmarked hfix' hx⟩

end RecurrenceFormal.DonorOrbit

#print axioms RecurrenceFormal.DonorOrbit.realize_firstReturn
#print axioms RecurrenceFormal.DonorOrbit.finish_rotation
