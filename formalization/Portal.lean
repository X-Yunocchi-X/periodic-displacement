import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-! The algebraic part of the transitive portal proof: use an allowed word to
visit a designated portal from each label, then return the full action to the
identity. The geometric marking and gluing hypotheses are external to this file. -/

namespace RecurrenceFormal.Portal

variable {G : Type*} [Group G]

def evaluate (w : List G) : G := w.reverse.prod

def legal (S : Set G) (w : List G) : Prop := ∀ g ∈ w, g ∈ S

theorem evaluate_nil : evaluate ([] : List G) = 1 := rfl

theorem evaluate_append (u v : List G) : evaluate (u ++ v) = evaluate v * evaluate u := by
  simp [evaluate, List.reverse_append, List.prod_append]

theorem evaluate_cons (g : G) (w : List G) : evaluate (g :: w) = evaluate w * g := by
  simp [evaluate, List.reverse_cons, List.prod_append]

theorem evaluate_singleton (g : G) : evaluate [g] = g := by simp [evaluate]

theorem evaluate_replicate (n : Nat) (g : G) :
    evaluate (List.replicate n g) = g ^ n := by
  induction n with
  | zero => simp [evaluate]
  | succ n ih => rw [List.replicate_succ, evaluate_cons, ih, pow_succ]

omit [Group G] in
theorem legal_append {S : Set G} {u v : List G} (hu : legal S u) (hv : legal S v) :
    legal S (u ++ v) := by
  intro g hg
  exact (List.mem_append.mp hg).elim (hu g) (hv g)

omit [Group G] in
theorem legal_replicate {S : Set G} {g : G} (hg : g ∈ S) (n : Nat) :
    legal S (List.replicate n g) := by
  intro x hx
  have he := List.eq_of_mem_replicate hx
  simpa [he] using hg

def achievable (S : Set G) (g : G) : Prop :=
  ∃ w : List G, legal S w ∧ evaluate w = g

theorem achievable_one (S : Set G) : achievable S 1 :=
  ⟨[], by simp [legal], evaluate_nil⟩

theorem achievable_of_mem {S : Set G} {g : G} (hg : g ∈ S) : achievable S g :=
  ⟨[g], by simpa [legal] using hg, evaluate_singleton _⟩

theorem achievable_mul {S : Set G} {a b : G}
    (ha : achievable S a) (hb : achievable S b) : achievable S (a*b) := by
  obtain ⟨u, hu, ha⟩ := ha
  obtain ⟨v, hv, hb⟩ := hb
  exact ⟨v ++ u, legal_append hv hu, by rw [evaluate_append, ha, hb]⟩

theorem achievable_invert_word {S : Set G} (hInv : ∀ a ∈ S, achievable S a⁻¹)
    (w : List G) (hw : legal S w) : achievable S (evaluate w)⁻¹ := by
  induction w with
  | nil => simp only [evaluate_nil, inv_one]; exact achievable_one S
  | cons a w ih =>
    have ha : a ∈ S := hw a (by simp)
    have ht : legal S w := fun g hg => hw g (by simp [hg])
    rw [evaluate_cons, mul_inv_rev]
    exact achievable_mul (hInv a ha) (ih ht)

def moves (a : G) (U : Subgroup G) : Set G := { g | ∃ u ∈ U, g = a*u }

theorem base_move (a : G) (U : Subgroup G) : a ∈ moves a U :=
  ⟨1, U.one_mem, (mul_one a).symm⟩

theorem base_inverse_move [Finite G] (a : G) (U : Subgroup G) :
    achievable (moves a U) a⁻¹ := by
  refine ⟨List.replicate (orderOf a - 1) a,
    legal_replicate (base_move a U) _, ?_⟩
  rw [evaluate_replicate]
  apply mul_right_cancel (b := a)
  rw [inv_mul_cancel, ← pow_succ, Nat.sub_add_cancel (orderOf_pos a),
    pow_orderOf_eq_one]

theorem inverse_move [Finite G] (a : G) (U : Subgroup G) :
    ∀ g ∈ moves a U, achievable (moves a U) g⁻¹ := by
  intro g hg
  obtain ⟨u, hu, rfl⟩ := hg
  have ha := base_inverse_move a U
  have hau : achievable (moves a U) (a * u⁻¹) :=
    achievable_of_mem ⟨u⁻¹, U.inv_mem hu, rfl⟩
  have hre := achievable_mul (achievable_mul ha hau) ha
  simpa [mul_assoc, mul_inv_rev] using hre

def legalSubgroup (S : Set G) (hInv : ∀ a ∈ S, achievable S a⁻¹) : Subgroup G where
  carrier := {g | achievable S g}
  one_mem' := achievable_one S
  mul_mem' := achievable_mul
  inv_mem' := by
    rintro a ⟨w, hw, rfl⟩
    exact achievable_invert_word hInv w hw

theorem achievable_of_closure [Finite G] (a : G) (U : Subgroup G) (g : G)
    (hg : g ∈ Subgroup.closure (moves a U)) :
    achievable (moves a U) g := by
  have hle : Subgroup.closure (moves a U) ≤
      legalSubgroup (moves a U) (inverse_move a U) :=
    (Subgroup.closure_le _).2 fun _ h => achievable_of_mem h
  exact hle hg

theorem nonempty_idle [Finite G] (a : G) (U : Subgroup G) :
    ∃ w : List G, w ≠ [] ∧ legal (moves a U) w ∧ evaluate w = 1 := by
  refine ⟨List.replicate (orderOf a) a, ?_, legal_replicate (base_move a U) _, ?_⟩
  · intro h
    have hlen := congrArg List.length h
    simp at hlen
    exact (Nat.ne_of_gt (orderOf_pos a)) hlen
  · rw [evaluate_replicate, pow_orderOf_eq_one]

section Scheduling

variable {X : Type*} [MulAction G X]

/-- Witness of a sequence of strictly increasing checkpoints, one per list
entry. Every checkpoint contributes a nonempty legal block. -/
inductive Visits (S : Set G) (z : X) : G → List X → List G → Prop
  | nil (g) : Visits S z g [] []
  | cons (g : G) (x : X) (xs : List X) (u v : List G) :
      u ≠ [] → legal S u → evaluate u • (g • x) = z →
      Visits S z (evaluate u * g) xs v → Visits S z g (x :: xs) (u ++ v)

theorem visits_legal {S : Set G} {z : X} {g : G} {xs : List X} {w : List G}
    (v : Visits S z g xs w) : legal S w := by
  induction v with
  | nil => simp [legal]
  | cons _ _ _ _ _ _ h _ _ ih => exact legal_append h ih

theorem visits_prefix {S : Set G} {z : X} {g : G} {xs : List X} {w : List G}
    (v : Visits S z g xs w) (x : X) (hx : x ∈ xs) :
    ∃ p r : List G, p ≠ [] ∧ w = p ++ r ∧ evaluate p • (g • x) = z := by
  induction v with
  | nil => simp at hx
  | cons g y ys u v hne _ hy hv ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨u, v, hne, rfl, hy⟩
    · obtain ⟨p, r, _, he, hz⟩ := ih hx
      refine ⟨u++p, r, ?_, ?_, ?_⟩
      · intro h
        exact hne (List.append_eq_nil_iff.mp h).1
      · simp [he, List.append_assoc]
      · rw [evaluate_append, mul_smul]
        simpa [mul_smul] using hz

/-- Algebraic return-id schedule used by the sewing argument. The hypothesis is
transitivity of the group generated by the actual allowed moves. -/
theorem return_identity_after_visiting [Finite G] (a : G) (U : Subgroup G)
    (hTrans : ∀ x z : X, ∃ g ∈ Subgroup.closure (moves a U), g • x = z)
    (z : X) (xs : List X) :
    ∃ w u : List G, Visits (moves a U) z 1 xs w ∧ legal (moves a U) u ∧
      evaluate (w ++ u) = 1 := by
  let S := moves a U
  have routes : ∀ xs : List X, ∀ g : G, ∃ w, Visits S z g xs w := by
    intro ls
    induction ls with
    | nil => intro g; exact ⟨[], .nil g⟩
    | cons x xs ih =>
      intro g
      obtain ⟨q, hq, hmove⟩ := hTrans (g • x) z
      obtain ⟨b, hb, hvalue⟩ := achievable_of_closure a U q hq
      obtain ⟨i, hi, hiLegal, hiVal⟩ := nonempty_idle a U
      let b' := i ++ b
      have hB' : b' ≠ [] := by
        intro h
        exact hi (List.append_eq_nil_iff.mp h).1
      have hLeg : legal S b' := legal_append hiLegal hb
      have hb' : evaluate b' = q := by
        change evaluate (i ++ b) = q
        rw [evaluate_append, hiVal, hvalue, mul_one]
      obtain ⟨v, hv⟩ := ih (evaluate b' * g)
      exact ⟨b' ++ v, .cons g x xs b' v hB' hLeg (by simpa [hb'] using hmove) hv⟩
  obtain ⟨w, hw⟩ := routes xs 1
  obtain ⟨u, hu, hval⟩ := achievable_invert_word (inverse_move a U) w (visits_legal hw)
  exact ⟨w, u, hw, hu, by rw [evaluate_append, hval, inv_mul_cancel]⟩

end Scheduling
end RecurrenceFormal.Portal

#print axioms RecurrenceFormal.Portal.return_identity_after_visiting
#print axioms RecurrenceFormal.Portal.visits_prefix

