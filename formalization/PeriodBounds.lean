import Chart

/-! Summing one period controls the first term for every injective periodic
solution, including periods not produced by the construction. -/
namespace RecurrenceFormal.Bounds

theorem periodic_multiples {f : Nat → Nat} {p : Nat}
    (h : ∀ n, f (n+p) = f n + p) (n m : Nat) :
    f (n+p*m) = f n+p*m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih, Nat.add_assoc]

def phaseOf {f : Nat → Nat} {p : Nat} (hp : 0<p) (i : Fin p) : Fin p :=
  (decode hp (f i.val)).1

def carryOf {f : Nat → Nat} {p : Nat} (hp : 0<p) (i : Fin p) : Nat :=
  (decode hp (f i.val)).2

theorem phaseOf_injective {f : Nat → Nat} {p : Nat} (hp : 0 < p)
    (hPer : ∀ n, f (n+p) = f n + p) (hInj : Function.Injective f) :
    Function.Injective (phaseOf (f:=f) hp) := by
  intro i j hpEq
  have hi := encode_decode hp (f i.val)
  have hj := encode_decode hp (f j.val)
  change (phaseOf (f:=f) hp i).val + p*carryOf (f:=f) hp i = f i.val at hi
  change (phaseOf (f:=f) hp j).val + p*carryOf (f:=f) hp j = f j.val at hj
  have hf : f (i.val + p*carryOf (f:=f) hp j) = f (j.val + p*carryOf (f:=f) hp i) := by
    rw [periodic_multiples hPer, periodic_multiples hPer, ← hi, ← hj, hpEq]
    omega
  have heq := hInj hf
  apply Fin.ext
  have hmod := congrArg (fun n : Nat => n % p) heq
  simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hmod

theorem shift_sum {f : Nat → Nat} {p : Nat} (hp : 0<p)
    (hPer : ∀ n, f (n+p) = f n+p) :
    (∑ i : Fin p, f (i.val+1)) = (∑ i : Fin p, f i.val)+p := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hp)
  rw [Fin.sum_univ_castSucc (f := fun i => f (i.val+1)),
    Fin.sum_univ_succ (f := fun i => f i.val)]
  change (∑ i : Fin d, f (i.val+1)) + f (d+1) = (f 0 + ∑ i : Fin d, f (i.val+1)) + (d+1)
  have h₀ : f (d+1) = f 0 + (d+1) := by simpa using hPer 0
  omega

theorem sum_carries {f : Nat → Nat} {p k : Nat} (hp : 0<p)
    (hPer : ∀ n, f (n+p) = f n+p) (hInj : Function.Injective f)
    (hRel : ∀ n, f (f n) = f (n+1)+k) :
    (∑ i : Fin p, carryOf (f:=f) hp i) = k+1 := by
  let F : Fin p → Fin p := phaseOf (f:=f) hp
  let w : Fin p → Nat := carryOf (f:=f) hp
  have hPhase := phaseOf_injective hp hPer hInj
  let E := Equiv.ofBijective F ⟨hPhase, Finite.surjective_of_injective hPhase⟩
  have hval (i : Fin p) : f i.val = (F i).val + p*w i := (encode_decode hp _).symm
  have lhs : (∑ i : Fin p, f (f i.val)) =
      (∑ i : Fin p, f i.val) + p*(∑ i : Fin p, w i) := by
    calc
      (∑ i : Fin p, f (f i.val)) = ∑ i : Fin p, (f (F i).val + p*w i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hval i, periodic_multiples hPer]
      _ = (∑ i : Fin p, f i.val) + p*(∑ i : Fin p, w i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp E (fun i : Fin p => f i.val)
  have rhs : (∑ i : Fin p, f (f i.val)) =
      (∑ i : Fin p, f i.val) + p + p*k := by
    simp_rw [hRel]
    rw [Finset.sum_add_distrib, shift_sum hp hPer]
    simp
  have he : p * (∑ i : Fin p, w i) = p*(k+1) := by
    rw [Nat.mul_succ]
    omega
  exact Nat.eq_of_mul_eq_mul_left hp he

theorem firstBound {f : Nat → Nat} {p k : Nat} (hp : 0<p)
    (hPer : ∀ n, f (n+p) = f n+p) (hInj : Function.Injective f)
    (hRel : ∀ n, f (f n) = f (n+1)+k) :
    positive f 1 ≤ (k+2)*p := by
  let i : Fin p := ⟨0, hp⟩
  have hi := encode_decode hp (f i.val)
  change (phaseOf (f:=f) hp i).val + p*carryOf (f:=f) hp i = f i.val at hi
  have hv := (phaseOf (f:=f) hp i).isLt
  have hh : carryOf (f:=f) hp i ≤ k+1 := by
    rw [← sum_carries hp hPer hInj hRel]
    exact Finset.single_le_sum (f := carryOf (f:=f) hp) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hmul := Nat.mul_le_mul_left p hh
  change f i.val + 1 ≤ (k+2)*p
  rw [Nat.mul_comm (k+2) p, Nat.mul_succ]
  omega

/-- The finite comparison that suffices to make the initial value arbitrarily
large. No estimate on the unreduced first output is assumed. -/
theorem largeFirst_of_separation {p : Nat} (hp : 0<p) (F : Fin p → Fin p)
    (w : Fin p → Nat) (M : Nat)
    (hSep : ∀ j ≤ M, F (Chart.root hp) ≠ shift hp j (Chart.root hp)) :
    M+1 < positive (lift hp F w) 1 := by
  let x := F (Chart.root hp)
  have hx : M < x.val := by
    by_contra hn
    have hle : x.val ≤ M := by omega
    apply hSep x.val hle
    apply Fin.ext
    change x.val = (0 + x.val) % p
    rw [Nat.zero_add, Nat.mod_eq_of_lt x.isLt]
  change M+1 < encode (stateLift F w (decode hp 0)) + 1
  have hroot : (decode hp 0).1 = Chart.root hp := by
    apply Fin.ext
    exact Nat.zero_mod p
  unfold encode stateLift
  simp only [hroot]
  change M+1 < x.val + p*((decode hp 0).2 + w (Chart.root hp)) + 1
  omega

end RecurrenceFormal.Bounds

#print axioms RecurrenceFormal.Bounds.sum_carries
#print axioms RecurrenceFormal.Bounds.firstBound
#print axioms RecurrenceFormal.Bounds.largeFirst_of_separation

