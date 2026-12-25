import CleanPortalTables
import Mathlib.GroupTheory.Coset.Basic

/-! Right Schreier cosets and the actual finite lifts of a clean packet.
No normality of R is used. -/
namespace RecurrenceFormal.FinitePacket

open Equiv SignedSewing

variable {Q : Type*} [Group Q]

abbrev Phase (R : Subgroup Q) := Quotient (QuotientGroup.rightRel R)

def classOf (R : Subgroup Q) (x : Q) : Phase R := Quotient.mk _ x

theorem class_eq {R : Subgroup Q} {x y : Q} :
    classOf R x = classOf R y ↔ y * x⁻¹ ∈ R :=
  ⟨fun h => QuotientGroup.rightRel_apply.mp (Quotient.exact h),
    fun h => Quotient.sound (QuotientGroup.rightRel_apply.mpr h)⟩

def rightMap (R : Subgroup Q) (g : Q) : Phase R → Phase R :=
  Quotient.lift (fun x => classOf R (x*g)) (by
    intro x y h
    apply class_eq.mpr
    rw [show y*g*(x*g)⁻¹ = y*x⁻¹ by group]
    exact QuotientGroup.rightRel_apply.mp h)

theorem rightMap_mk (R : Subgroup Q) (g x : Q) :
    rightMap R g (classOf R x) = classOf R (x*g) := rfl

/-- Genuine right action on right R-cosets, represented by
permutations using ordinary function composition. -/
def rightPerm (R : Subgroup Q) (g : Q) : Perm (Phase R) where
  toFun := rightMap R g
  invFun := rightMap R g⁻¹
  left_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h x => change classOf R ((x*g)*g⁻¹) = classOf R x; simp [mul_assoc]
  right_inv := by
    intro a
    induction a using Quotient.inductionOn with
    | h x => change classOf R ((x*g⁻¹)*g) = classOf R x; simp [mul_assoc]

theorem rightPerm_mk (R : Subgroup Q) (g x : Q) :
    rightPerm R g (classOf R x) = classOf R (x*g) := rfl

theorem rightPerm_inv_mk (R : Subgroup Q) (g x : Q) :
    (rightPerm R g).symm (classOf R x) = classOf R (x*g⁻¹) := rfl

theorem rightPerm_mul (R : Subgroup Q) (g h : Q) :
    rightPerm R (g*h) = rightPerm R h * rightPerm R g := by
  apply Equiv.ext
  intro a
  induction a using Quotient.inductionOn with
  | h x =>
      change classOf R (x*(g*h)) = classOf R ((x*g)*h)
      rw [mul_assoc]

variable {G I K : Type*}

def tailWord (ρ : G → Q) (w : Nat → Letter G) : Nat → Q
  | 0 => 1
  | i+1 => tailWord ρ w i * signed ρ (w i)

/-- In a negative occurrence the forward arrow source is the end of
the traversed edge, not the beginning. -/
def slotWord (ρ : G → Q) (w : Nat → Letter G) (i : Nat) : Q :=
  match w i with
  | .pos _ => tailWord ρ w i
  | .neg g => tailWord ρ w i * (ρ g)⁻¹

theorem prefix_coset (R : Subgroup Q) (ρ : G → Q) (w : Nat → Letter G) (i : Nat) (x : Q) :
    runPrefix (fun g => rightPerm R (ρ g)) w i (classOf R x) =
      classOf R (x*tailWord ρ w i) := by
  induction i with
  | zero => simp [runPrefix, tailWord, Perm.one_apply]
  | succ i ih =>
      simp only [runPrefix, Perm.mul_apply, ih, tailWord, ← mul_assoc]
      cases h : w i <;> rfl

theorem source_coset (R : Subgroup Q) (ρ : G → Q) (w : Nat → Letter G) (i : Nat) (x : Q) :
    sourceAt (fun g => rightPerm R (ρ g)) w i (classOf R x) =
      classOf R (x*slotWord ρ w i) := by
  simp only [sourceAt, prefix_coset, slotWord]
  cases h : w i <;> simp only [h,arrowSource,id_eq,rightPerm_inv_mk,mul_assoc]

theorem relation_on_cosets (R : Subgroup Q) (ρ : G → Q) (w : Nat → Letter G) (n : Nat)
    (h : tailWord ρ w n = 1) :
    runPrefix (fun g => rightPerm R (ρ g)) w n = 1 := by
  apply Equiv.ext
  intro x
  induction x using Quotient.inductionOn with
  | h x =>
      change runPrefix (fun g => rightPerm R (ρ g)) w n (classOf R x) = (1 : Perm (Phase R)) (classOf R x)
      rw [prefix_coset, h, mul_one, Perm.one_apply]

def label (R : Subgroup Q) (q c : Q) (r : R) : Phase R :=
  classOf R (q*(r : Q)*c)

abbrev Token (R : Subgroup Q) (kind : I → K) (k : K) :=
  R × {i : I // kind i = k}

def typedLabel (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → K)
    (k : K) (t : Token R kind k) : Phase R :=
  label R q (c t.2.val) t.1

def Clean (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → K) : Prop :=
  ∀ k, Function.Injective (typedLabel R q c kind k)

def tokenPerm (R : Subgroup Q) (kind : I → K) (k : K) (u : R) :
    Perm (Token R kind k) :=
  (Equiv.mulLeft u).prodCongr (Equiv.refl _)

noncomputable def rotate (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → K)
    (h : Clean R q c kind) (u : R) (k : K) : Perm (Phase R) := by
  classical
  exact (tokenPerm R kind k u).extendDomain (Equiv.ofInjective (typedLabel R q c kind k) (h k))

theorem rotate_label (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → K)
    (h : Clean R q c kind) (u : R) (k : K) (r : R) (i : {i : I // kind i = k}) :
    rotate R q c kind h u k (typedLabel R q c kind k (r,i)) =
      typedLabel R q c kind k (u*r,i) := by
  classical
  exact Perm.extendDomain_apply_image (tokenPerm R kind k u)
    (Equiv.ofInjective (typedLabel R q c kind k) (h k)) (r,i)

theorem rotate_outside (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → K)
    (h : Clean R q c kind) (u : R) (k : K) (x : Phase R)
    (hx : x ∉ Set.range (typedLabel R q c kind k)) : rotate R q c kind h u k x = x := by
  classical
  exact Perm.extendDomain_apply_not_subtype (tokenPerm R kind k u)
    (Equiv.ofInjective (typedLabel R q c kind k) (h k)) hx

/-- The rotations act transitively on the copies of any one fixed mark type. -/
theorem rotate_transitive_on_copies (R : Subgroup Q) (q : Q) (c : I → Q) (kind : I → K)
    (h : Clean R q c kind) (k : K) (i : {i : I // kind i = k}) (r s : R) :
    ∃ u : R, rotate R q c kind h u k (typedLabel R q c kind k (r,i)) =
      typedLabel R q c kind k (s,i) := by
  refine ⟨s*r⁻¹,?_⟩
  rw [rotate_label]
  simp [mul_assoc]

/-- Every transport in the old line table is right multiplication on the
R-coordinate, which commutes with all left-regular packet rotations. -/
theorem transport_slot (R : Subgroup Q) (ρ : G → Q) (w : Nat → Letter G)
    (q cCell cMark : Q) (i : Nat) (v r : R)
    (h : cCell * slotWord ρ w i = (v : Q) * cMark) :
    sourceAt (fun g => rightPerm R (ρ g)) w i (label R q cCell r) =
      label R q cMark (r*v) := by
  unfold label
  rw [source_coset, mul_assoc (q*(r : Q)), h]
  simp only [Subgroup.coe_mul, mul_assoc]

theorem unique_start_from_mark (R : Subgroup Q) (ρ : G → Q) (w : Nat → Letter G)
    (q cCell cMark : Q) (i : Nat) (v r : R)
    (h : cCell * slotWord ρ w i = (v : Q) * cMark) {x : Phase R}
    (hx : sourceAt (fun g => rightPerm R (ρ g)) w i x = label R q cMark r) :
    x = label R q cCell (r*v⁻¹) := by
  apply sourceAt_injective (fun g => rightPerm R (ρ g)) w i
  rw [hx, transport_slot R ρ w q cCell cMark i v (r*v⁻¹) h]
  simp [mul_assoc]

end RecurrenceFormal.FinitePacket

#print axioms RecurrenceFormal.FinitePacket.source_coset
#print axioms RecurrenceFormal.FinitePacket.rotate_transitive_on_copies
#print axioms RecurrenceFormal.FinitePacket.unique_start_from_mark
