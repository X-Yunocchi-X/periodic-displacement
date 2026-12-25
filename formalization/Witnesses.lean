import Core

/-! Independently checkable, kernel-reduced finite certificates. -/

namespace RecurrenceFormal
namespace Explicit

def kOnePhase : Fin 6 → Fin 6 := shift (by decide) 2

def kOneCarry (i : Fin 6) : Nat :=
  if i.val = 1 ∨ i.val = 2 then 1 else 0

theorem kOnePhaseCheck :
    ∀ i, kOnePhase (kOnePhase i) =
      shift (by decide) 1 (kOnePhase (shift (by decide) 1 i)) := by decide

theorem kOneCarryCheck :
    ∀ i, kOneCarry i + kOneCarry (kOnePhase i) =
      wind 1 i + kOneCarry (shift (by decide) 1 i) +
        wind 1 (kOnePhase (shift (by decide) 1 i)) := by decide

def kOne : Nat → Nat := positive (lift (by decide) kOnePhase kOneCarry)

theorem kOne_positive (n : Nat) : 0 < kOne n := positive_value _ n

theorem kOne_recurrence (n : Nat) (hn : 1 ≤ n) :
    kOne (kOne n) = kOne (n+1) + 1 :=
  positive_relation
    (recurrence_lift (by decide) kOnePhase kOneCarry kOnePhaseCheck kOneCarryCheck)
    n hn

theorem kOne_period (n : Nat) (hn : 1 ≤ n) : kOne (n+6) = kOne n + 6 :=
  positive_period (periodic_lift (by decide) kOnePhase kOneCarry) n hn

theorem kOne_nonstandard : kOne 2 ≠ 2 + 2 := by decide

theorem kOne_firstSix :
    [kOne 1, kOne 2, kOne 3, kOne 4, kOne 5, kOne 6] = [3,10,11,6,1,2] := by decide

theorem kOne_has_exact_holes :
    ∀ y : Nat, 1 ≤ y → ((∃ n : Nat, 1 ≤ n ∧ kOne n = y) ↔ (y ≠ 4 ∧ y ≠ 5)) := by
  intro y hy
  let I := shift (p:=6) (by decide) 4
  have hL : ∀ i, I (kOnePhase i) = i := by decide
  have hR : ∀ i, kOnePhase (I i) = i := by decide
  have hRange : (∃ n : Nat, 1 ≤ n ∧ kOne n = y) ↔
      ∃ n, lift (by decide) kOnePhase kOneCarry n = y - 1 := by
    constructor
    · rintro ⟨n, hn, h⟩
      refine ⟨n-1, ?_⟩
      change lift (by decide) kOnePhase kOneCarry (n - 1) + 1 = y at h
      omega
    · rintro ⟨n, h⟩
      refine ⟨n+1, by omega, ?_⟩
      change lift (by decide) kOnePhase kOneCarry (n + 1 - 1) + 1 = y
      rw [Nat.add_sub_cancel, h]
      omega
  rw [hRange, range_lift_iff (by decide) kOnePhase I kOneCarry hL hR]
  let j := (decode (p:=6) (by decide) (y - 1)).1
  let q := (decode (p:=6) (by decide) (y - 1)).2
  change kOneCarry (I j) ≤ q ↔ y ≠ 4 ∧ y ≠ 5
  have hy' : j.val + 6*q = y - 1 := encode_decode (by decide) (y-1)
  have hw : ∀ z : Fin 6, kOneCarry (I z) = (if z.val = 3 ∨ z.val = 4 then 1 else 0) := by decide
  rw [hw]
  have hj := j.isLt
  split <;> rename_i h <;> omega

namespace Surface

def mod24 (x : Nat) : Fin 24 := ⟨x % 24, Nat.mod_lt x (by decide)⟩

def t6 (x : Nat) : Nat := #[1,0,3,2,5,4][x % 6]!

def b6 (x : Nat) : Nat := #[0,2,4,3,1,5][x % 6]!

def d (j : Nat) : Bool := j == 1 || j == 2 || j == 4

def Tb (x : Fin 24) : Fin 24 := mod24 (6*(x.val/6) + t6 x.val)

def B (x : Fin 24) : Fin 24 := mod24 (6*(x.val/6) + b6 x.val)

def sewn (x : Fin 24) : Fin 24 :=
  let s := x.val / 6
  let j := t6 x.val
  if d j then mod24 (6 * ((s+1)%4) + (if s<3 then b6 j else j))
  else mod24 (6*s+j)

def joined (x : Fin 24) : Fin 24 :=
  let s := x.val / 6
  if s < 3 ∧ t6 x.val = 0 then mod24 (6*((s+1)%3)) else sewn x

def invert (g : Fin 24 → Fin 24) (x : Fin 24) : Fin 24 :=
  ((List.finRange 24).find? fun y => g y == x).getD 0

theorem all_bijective :
    (∀ x, invert sewn (sewn x) = x ∧ sewn (invert sewn x) = x) ∧
    (∀ x, invert joined (joined x) = x ∧ joined (invert joined x) = x) ∧
    (∀ x, invert B (B x) = x ∧ B (invert B x) = x) ∧
    (∀ x, invert Tb (Tb x) = x ∧ Tb (invert Tb x) = x) := by decide

/-- Chronological word [t,b][u,v], with u=b and v=t before sewing. -/
def relator (t : Fin 24 → Fin 24) (x : Fin 24) : Fin 24 :=
  invert Tb (invert B (Tb (B (invert B (invert t (B (t x)))))))

theorem sewn_relator : ∀ x, relator sewn x = x := by decide
theorem joined_relator : ∀ x, relator joined x = x := by decide

def iter (f : Fin 24 → Fin 24) : Nat → Fin 24 → Fin 24
  | 0, x => x
  | n+1, x => f (iter f n x)

theorem sewn_orbits_of_length_eight :
    ∀ x, iter sewn 8 x = x ∧ ∀ i : Fin 7, iter sewn (i.val+1) x ≠ x := by decide

theorem joined_cycle_check : ∀ x : Fin 24,
    (List.finRange 24).any (fun j => decide (iter joined j.val 0 = x)) = true := by decide

theorem joined_single_cycle (x : Fin 24) : ∃ j : Fin 24, iter joined j.val 0 = x := by
  obtain ⟨j, _, hj⟩ := List.any_eq_true.mp (joined_cycle_check x)
  exact ⟨j, of_decide_eq_true hj⟩

theorem unused_mark_retained : joined 19 = 18 ∧ B 18 = 18 := by decide

end Surface
end Explicit
end RecurrenceFormal

#print axioms RecurrenceFormal.Explicit.kOne_recurrence
#print axioms RecurrenceFormal.Explicit.kOne_has_exact_holes
#print axioms RecurrenceFormal.Explicit.Surface.joined_relator
#print axioms RecurrenceFormal.Explicit.Surface.joined_single_cycle

