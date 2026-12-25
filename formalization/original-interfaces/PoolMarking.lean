import ExtractCosetTables

/-! A pool of disjoint marked-arrow sets: extend every local compatible
permutation on its own pool part and fix all unmarked vertices. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {B G X : Type*}

def allMarks (a : B → G → Set X) (g : G) : Set X := {x | ∃ k, x ∈ a k g}

noncomputable def which (S : B → Set X) (x : X) : Option B := by
  classical
  exact if hx : ∃ i, x ∈ S i then some hx.choose else none

theorem which_inside (S : B → Set X) {x : X} {i : B} (h : which S x = some i) : x ∈ S i := by
  classical
  unfold which at h
  split at h
  · rename_i hx
    have he : hx.choose = i := Option.some.inj h
    exact he ▸ hx.choose_spec
  · cases h

theorem which_of_mem (S : B → Set X) {x : X} {i : B} (hx : x ∈ S i)
    (unique : ∀ j, x ∈ S j → i = j) : which S x = some i := by
  classical
  unfold which
  have h : ∃ j, x ∈ S j := ⟨i,hx⟩
  rw [dif_pos h]
  exact congrArg some (unique h.choose h.choose_spec).symm

theorem which_of_outside (S : B → Set X) {x : X} (hx : ¬∃ i, x ∈ S i) :
    which S x = none := by
  classical
  unfold which
  rw [dif_neg hx]

theorem Perm.piece_preserves_inv (e : Perm X) (A : Set X) (h : Preserves e A) :
    Preserves e.symm A := by
  intro x
  simpa only [Equiv.apply_symm_apply] using (h (e.symm x)).symm

noncomputable def patchFunction (S : B → Set X) (f : B → Perm X) (x : X) : X :=
  match which S x with
  | none => x
  | some i => f i x

theorem patchFunction_on (S : B → Set X) (f : B → Perm X)
    (disj : ∀ i j x, x ∈ S i → x ∈ S j → i = j) {i : B} {x : X} (hx : x ∈ S i) :
    patchFunction S f x = f i x := by
  unfold patchFunction
  rw [which_of_mem S hx (fun j => disj i j x hx)]

theorem patchFunction_off (S : B → Set X) (f : B → Perm X) {x : X}
    (hx : ¬∃ i, x ∈ S i) : patchFunction S f x = x := by
  unfold patchFunction
  rw [which_of_outside S hx]

theorem patchFunction_left_inv (S : B → Set X) (f : B → Perm X)
    (disj : ∀ i j x, x ∈ S i → x ∈ S j → i = j)
    (hp : ∀ i, Preserves (f i) (S i)) :
    Function.LeftInverse (patchFunction S (fun i => (f i).symm)) (patchFunction S f) := by
  classical
  intro x
  by_cases hx : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := hx
    rw [patchFunction_on S f disj hi,
      patchFunction_on S _ disj ((hp i x).2 hi), Equiv.symm_apply_apply]
  · rw [patchFunction_off S f hx, patchFunction_off S _ hx]

noncomputable def patchPerm (S : B → Set X) (f : B → Perm X)
    (disj : ∀ i j x, x ∈ S i → x ∈ S j → i = j)
    (hp : ∀ i, Preserves (f i) (S i)) : Perm X where
  toFun := patchFunction S f
  invFun := patchFunction S (fun i => (f i).symm)
  left_inv := patchFunction_left_inv S f disj hp
  right_inv := patchFunction_left_inv S (fun i => (f i).symm) disj
    (fun i => Perm.piece_preserves_inv (f i) (S i) (hp i))

theorem patchPerm_on (S : B → Set X) (f : B → Perm X)
    (disj : ∀ i j x, x ∈ S i → x ∈ S j → i = j)
    (hp : ∀ i, Preserves (f i) (S i)) {i : B} {x : X} (hx : x ∈ S i) :
    patchPerm S f disj hp x = f i x := patchFunction_on S f disj hx

theorem patchPerm_preserves_parts (S C : B → Set X) (f : B → Perm X)
    (disj : ∀ i j x, x ∈ S i → x ∈ S j → i = j)
    (hp : ∀ i, Preserves (f i) (S i)) (hC : ∀ i, Preserves (f i) (C i))
    (sub : ∀ i, C i ⊆ S i) (k : B) : Preserves (patchPerm S f disj hp) (C k) := by
  classical
  intro x
  constructor
  · intro hx
    have hS : patchPerm S f disj hp x ∈ S k := sub k hx
    have hi : (patchPerm S f disj hp).symm (patchPerm S f disj hp x) =
        (f k).symm (patchPerm S f disj hp x) :=
      patchFunction_on S (fun i => (f i).symm) disj hS
    rw [Equiv.symm_apply_apply] at hi
    exact hi.symm ▸ ((Perm.piece_preserves_inv (f k) (C k) (hC k) _).2 hx)
  · intro hx
    rw [patchPerm_on S f disj hp (sub k hx)]
    exact (hC k x).2 hx

noncomputable def poolMarking (p : G → Perm X) (a b : B → G → Set X) (j : B → G → Perm X)
    (hA : ∀ k g, Preserves (j k g) (a k g)) (hB : ∀ k g, Preserves (j k g) (b k g))
    (sep : ∀ k g x, x ∈ a k g → x ∉ b k g)
    (disj : ∀ g k l x, x ∈ a k g ∪ b k g → x ∈ a l g ∪ b l g → k = l) :
    Marking G X where
  original := p
  matching g := patchPerm (fun k => a k g ∪ b k g) (fun k => j k g) (disj g)
    (fun k => union_preserves (hA k g) (hB k g))
  highTarget := allMarks a
  highSource := allMarks b
  targetPres g x := by
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,(patchPerm_preserves_parts _ _ _ _ _ (fun i => hA i g)
        (fun _ _ h => Or.inl h) k x).1 hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,(patchPerm_preserves_parts _ _ _ _ _ (fun i => hA i g)
        (fun _ _ h => Or.inl h) k x).2 hk⟩
  sourcePres g x := by
    constructor
    · rintro ⟨k,hk⟩
      exact ⟨k,(patchPerm_preserves_parts _ _ _ _ _ (fun i => hB i g)
        (fun _ _ h => Or.inr h) k x).1 hk⟩
    · rintro ⟨k,hk⟩
      exact ⟨k,(patchPerm_preserves_parts _ _ _ _ _ (fun i => hB i g)
        (fun _ _ h => Or.inr h) k x).2 hk⟩
  separated g x := by
    rintro ⟨k,hk⟩ ⟨l,hl⟩
    have he := disj g k l x (Or.inl hk) (Or.inr hl)
    subst l
    exact sep k g x hk hl

theorem poolMarking_on (p : G → Perm X) (a b : B → G → Set X) (j : B → G → Perm X)
    (hA : ∀ k g, Preserves (j k g) (a k g)) (hB : ∀ k g, Preserves (j k g) (b k g))
    (sep : ∀ k g x, x ∈ a k g → x ∉ b k g)
    (disj : ∀ g k l x, x ∈ a k g ∪ b k g → x ∈ a l g ∪ b l g → k = l)
    (k : B) (g : G) (x : X) (hx : x ∈ a k g ∪ b k g) :
    (poolMarking p a b j hA hB sep disj).matching g x = j k g x :=
  patchPerm_on (fun k => a k g ∪ b k g) (fun k => j k g) (disj g)
    (fun k => union_preserves (hA k g) (hB k g)) hx

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.poolMarking_on
