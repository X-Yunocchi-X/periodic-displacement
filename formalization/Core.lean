import Lean

/-! Integer carry lift of a finite phase. Nat indices below are zero-based until
    the explicit positive-index conversion. This file contains no placeholders. -/

namespace RecurrenceFormal

def encode {p : Nat} (x : Fin p × Nat) : Nat := x.1.val + p * x.2

def decode {p : Nat} (hp : 0 < p) (n : Nat) : Fin p × Nat :=
  (⟨n % p, Nat.mod_lt n hp⟩, n / p)

theorem encode_decode {p : Nat} (hp : 0 < p) (n : Nat) :
    encode (decode hp n) = n :=
  Nat.mod_add_div n p

theorem decode_encode {p : Nat} (hp : 0 < p) (x : Fin p × Nat) :
    decode hp (encode x) = x := by
  rcases x with ⟨i, q⟩
  apply Prod.ext
  · apply Fin.ext
    change (i.val + p * q) % p = i.val
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  · change (i.val + p * q) / p = q
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt i.isLt, Nat.zero_add]

def shift {p : Nat} (hp : 0 < p) (d : Nat) (i : Fin p) : Fin p :=
  (decode hp (i.val + d)).1

def wind {p : Nat} (d : Nat) (i : Fin p) : Nat := (i.val + d) / p

def phaseShift {p : Nat} (hp : 0 < p) (d : Nat) (x : Fin p × Nat) :
    Fin p × Nat := (shift hp d x.1, x.2 + wind d x.1)

theorem encode_phaseShift {p : Nat} (hp : 0 < p) (d : Nat)
    (x : Fin p × Nat) :
    encode (phaseShift hp d x) = encode x + d := by
  change (x.1.val + d) % p + p * (x.2 + (x.1.val + d) / p) =
    x.1.val + p * x.2 + d
  have h := Nat.mod_add_div (x.1.val + d) p
  rw [Nat.mul_add]
  omega

theorem decode_add {p : Nat} (hp : 0 < p) (d n : Nat) :
    decode hp (n + d) = phaseShift hp d (decode hp n) := by
  rw [← decode_encode hp (phaseShift hp d (decode hp n)),
    encode_phaseShift, encode_decode]

def stateLift {p : Nat} (F : Fin p → Fin p) (w : Fin p → Nat)
    (x : Fin p × Nat) : Fin p × Nat := (F x.1, x.2 + w x.1)

def lift {p : Nat} (hp : 0 < p) (F : Fin p → Fin p)
    (w : Fin p → Nat) (n : Nat) : Nat :=
  encode (stateLift F w (decode hp n))

theorem decode_lift {p : Nat} (hp : 0 < p) (F : Fin p → Fin p)
    (w : Fin p → Nat) (n : Nat) :
    decode hp (lift hp F w n) = stateLift F w (decode hp n) := by
  exact decode_encode hp _

theorem periodic_lift {p : Nat} (hp : 0 < p) (F : Fin p → Fin p)
    (w : Fin p → Nat) (n : Nat) :
    lift hp F w (n + p) = lift hp F w n + p := by
  unfold lift
  have phase : (decode hp (n+p)).1 = (decode hp n).1 := by
    apply Fin.ext
    change (n + p) % p = n % p
    simpa only [Nat.mul_one] using (Nat.add_mul_mod_self_left n p 1)
  have depth : (decode hp (n+p)).2 = (decode hp n).2 + 1 := by
    change (n+p)/p = n/p + 1
    simpa only [Nat.mul_one] using (Nat.add_mul_div_left n 1 hp)
  unfold encode stateLift
  simp only [phase, depth]
  rw [show ((decode hp n).2 + 1 + w ((decode hp n).1)) =
    (((decode hp n).2 + w ((decode hp n).1)) + 1) by omega,
    Nat.mul_add, Nat.mul_one, Nat.add_assoc]

/-- Phase equality and matching total carries imply the full integer equation. -/
theorem recurrence_lift {p k : Nat} (hp : 0 < p) (F : Fin p → Fin p)
    (w : Fin p → Nat)
    (hPhase : ∀ i, F (F i) = shift hp k (F (shift hp 1 i)))
    (hCarry : ∀ i, w i + w (F i) =
      wind 1 i + w (shift hp 1 i) + wind k (F (shift hp 1 i)))
    (n : Nat) :
    lift hp F w (lift hp F w n) = lift hp F w (n + 1) + k := by
  calc
    lift hp F w (lift hp F w n) =
        encode (stateLift F w (stateLift F w (decode hp n))) := by
          unfold lift
          rw [decode_encode]
    _ = encode (phaseShift hp k (stateLift F w (phaseShift hp 1 (decode hp n)))) := by
          congr 1
          apply Prod.ext
          · exact hPhase (decode hp n).1
          · change ((decode hp n).2 + w (decode hp n).1) + w (F (decode hp n).1) =
              ((decode hp n).2 + wind 1 (decode hp n).1 + w (shift hp 1 (decode hp n).1)) +
                wind k (F (shift hp 1 (decode hp n).1))
            have h := hCarry (decode hp n).1
            omega
    _ = lift hp F w (n + 1) + k := by
          rw [encode_phaseShift, ← decode_add]
          rfl

/-- An exact first-level missing-output criterion, valid without any search. -/
theorem range_lift_iff {p : Nat} (hp : 0 < p) (F I : Fin p → Fin p)
    (w : Fin p → Nat) (hL : ∀ i, I (F i) = i) (hR : ∀ j, F (I j) = j)
    (y : Nat) :
    (∃ n, lift hp F w n = y) ↔ w (I (decode hp y).1) ≤ (decode hp y).2 := by
  constructor
  · rintro ⟨n, hn⟩
    rw [← hn, decode_lift]
    change w (I (F (decode hp n).1)) ≤ (decode hp n).2 + w (decode hp n).1
    rw [hL]
    omega
  · intro hw
    let i := I (decode hp y).1
    let z : Fin p × Nat := (i, (decode hp y).2 - w i)
    have hz : stateLift F w z = decode hp y := by
      apply Prod.ext
      · exact hR (decode hp y).1
      · change (decode hp y).2 - w i + w i = (decode hp y).2
        change w i ≤ (decode hp y).2 at hw
        omega
    refine ⟨encode z, ?_⟩
    unfold lift
    rw [decode_encode, hz, encode_decode]

def positive (f : Nat → Nat) (n : Nat) : Nat := f (n - 1) + 1

theorem positive_value (f : Nat → Nat) (n : Nat) : 0 < positive f n := by
  unfold positive
  omega

theorem positive_relation {f : Nat → Nat} {k : Nat}
    (h : ∀ n, f (f n) = f (n+1) + k) (n : Nat) (hn : 1 ≤ n) :
    positive f (positive f n) = positive f (n+1) + k := by
  unfold positive
  rw [Nat.add_sub_cancel, h]
  have hi : n - 1 + 1 = n + 1 - 1 := by omega
  rw [hi]
  omega

theorem positive_period {f : Nat → Nat} {p : Nat}
    (h : ∀ n, f (n+p) = f n + p) (n : Nat) (hn : 1 ≤ n) :
    positive f (n+p) = positive f n + p := by
  unfold positive
  have hi : n+p-1 = n-1+p := by omega
  rw [hi, h]
  omega

/-- A nonstandard finite phase gives a genuine nonstandard numerical output. -/
theorem nonstandard_lift {p k : Nat} (hp : 0 < p) (F : Fin p → Fin p)
    (w : Fin p → Nat) (i : Fin p) (hi : F i ≠ shift hp (k+1) i) :
    positive (lift hp F w) (i.val+1) ≠ (i.val+1)+(k+1) := by
  intro h
  unfold positive at h
  rw [Nat.add_sub_cancel] at h
  have h' : lift hp F w i.val = i.val + (k+1) := by omega
  have hd := congrArg (decode hp) h'
  rw [decode_lift] at hd
  have hr : (decode hp i.val).1 = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  apply hi
  have hf := congrArg Prod.fst hd
  simpa only [stateLift, Prod.fst, hr, shift] using hf

end RecurrenceFormal

#print axioms RecurrenceFormal.recurrence_lift
#print axioms RecurrenceFormal.range_lift_iff
#print axioms RecurrenceFormal.positive_relation

