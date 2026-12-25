import Core
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

/-! Exact cell-terminal accounting for the high-chain chart, and its positive
integer lift. No source theorem asserting the existence of the chart is imported
or postulated: the finite phase, the phase relation, and the chart equations are
explicit inputs to the conditional theorem. -/

namespace RecurrenceFormal.Chart

def root {p : Nat} (hp : 0 < p) : Fin p := ⟨0, hp⟩

def hits {p : Nat} (x y : Fin p) : Nat := if x = y then 1 else 0

theorem shift_add {p : Nat} (hp : 0 < p) (d e : Nat) (i : Fin p) :
    shift hp (d+e) i = shift hp e (shift hp d i) := by
  have h := congrArg Prod.fst (decode_add hp e (i.val + d))
  simpa [shift, phaseShift, Nat.add_assoc] using h

theorem wind_add {p : Nat} (hp : 0 < p) (d e : Nat) (i : Fin p) :
    wind (d+e) i = wind d i + wind e (shift hp d i) := by
  have h := congrArg Prod.snd (decode_add hp e (i.val + d))
  simpa [wind, shift, phaseShift, decode, Nat.add_assoc] using h

theorem shift_zero {p : Nat} (hp : 0 < p) (i : Fin p) : shift hp 0 i = i := by
  apply Fin.ext
  simpa [shift, decode] using Nat.mod_eq_of_lt i.isLt

theorem shift_one_val {p : Nat} (hp : 0 < p) (i : Fin p) :
    (shift hp 1 i).val = if i.val+1 = p then 0 else i.val+1 := by
  change (i.val + 1) % p = _
  by_cases h : i.val+1 = p
  · simp [h]
  · have hi := i.isLt
    simp [h, Nat.mod_eq_of_lt (show i.val+1 < p by omega)]

theorem wind_one_hits {p : Nat} (hp : 0 < p) (i : Fin p) :
    wind 1 i = hits (shift hp 1 i) (root hp) := by
  by_cases h : i.val+1 = p
  · have e : shift hp 1 i = root hp := Fin.ext (by simp [shift_one_val hp i, h, root])
    simp [wind, h, hits, e, Nat.div_self hp]
  · have hi := i.isLt
    have e : shift hp 1 i ≠ root hp := by
      intro he
      have hr := congrArg Fin.val he
      simp [shift_one_val hp i, h, root] at hr
    simp [wind, hits, e, Nat.div_eq_of_lt (show i.val+1 < p by omega)]

theorem shift_one_injective {p : Nat} (hp : 0 < p) :
    Function.Injective (shift hp 1) := by
  intro i j h
  have hv := congrArg Fin.val h
  rw [shift_one_val, shift_one_val] at hv
  by_cases hi : i.val+1=p <;> by_cases hj : j.val+1=p <;>
    simp [hi, hj] at hv
  all_goals
    apply Fin.ext
    omega

theorem shift_all_injective {p : Nat} (hp : 0 < p) (d : Nat) :
    Function.Injective (shift hp d) := by
  induction d with
  | zero =>
    intro i j h
    simpa only [shift_zero] using h
  | succ d ih =>
    intro i j h
    rw [shift_add, shift_add] at h
    exact ih (shift_one_injective hp h)

theorem hits_injective {p : Nat} {f : Fin p → Fin p}
    (hf : Function.Injective f) (x y : Fin p) :
    hits (f x) (f y) = hits x y := by
  simp [hits, hf.eq_iff]

/-- Carries on a suffix of d successor arrows, counted from its terminal end. -/
theorem wind_terminal_sum {p : Nat} (hp : 0 < p) (d : Nat) (i : Fin p) :
    wind d i = ∑ j : Fin d, hits (shift hp d i) (shift hp j.val (root hp)) := by
  induction d with
  | zero => simp [wind, Nat.div_eq_of_lt i.isLt]
  | succ d ih =>
    rw [Fin.sum_univ_succ, wind_add hp d 1, ih, wind_one_hits]
    have hfirst : hits (shift hp (d+1) i) (shift hp ((0 : Fin (d+1)).val) (root hp))
        = hits (shift hp 1 (shift hp d i)) (root hp) := by
      rw [Fin.val_zero, shift_zero, shift_add]
    rw [hfirst]
    have hs : (∑ j : Fin d, hits (shift hp (d+1) i) (shift hp j.succ.val (root hp))) =
        ∑ j : Fin d, hits (shift hp d i) (shift hp j.val (root hp)) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp only [Fin.val_succ]
      rw [shift_add hp d 1, shift_add hp j.val 1, hits_injective (shift_one_injective hp)]
    rw [hs, Nat.add_comm]

def chartCarry {p k : Nat} (F : Fin p → Fin p) (P : Fin (k+1) → Fin p)
    (i : Fin p) : Nat :=
  ∑ j, hits (F i) (P j)

/-- Every chart terminal on the FF side is accounted for on the TFT^k side.
The addition deliberately counts multiplicities, so no distinctness is needed
for this equality. -/
theorem chart_carries {p k : Nat} (hp : 0 < p) (F : Fin p → Fin p)
    (P : Fin (k+1) → Fin p) (hF : Function.Injective F)
    (hPhase : ∀ i, F (F i) = shift hp k (F (shift hp 1 i)))
    (hFirst : P 0 = shift hp k (F (root hp)))
    (hChain : ∀ j : Fin k, P j.succ = shift hp k (P j.castSucc))
    (hLast : F (P 0) = shift hp k (P (Fin.last k)))
    (hLow : ∀ j : Fin k, F (P j.succ) = shift hp j.val (root hp))
    (i : Fin p) :
    chartCarry F P i + chartCarry F P (F i) =
      wind 1 i + chartCarry F P (shift hp 1 i) + wind k (F (shift hp 1 i)) := by
  let y := F (F i)
  have hh : y = shift hp k (F (shift hp 1 i)) := hPhase i
  have leftFirst : chartCarry F P i = ∑ j, hits y (F (P j)) := by
    unfold chartCarry
    apply Finset.sum_congr rfl
    intro j hj
    exact (hits_injective hF (F i) (P j)).symm
  have leftSecond : chartCarry F P (F i) = ∑ j, hits y (P j) := rfl
  have rightFirst : wind 1 i = hits y (P 0) := by
    rw [wind_one_hits, hh, hFirst,
      hits_injective (shift_all_injective hp k), hits_injective hF]
  have rightMiddle : chartCarry F P (shift hp 1 i) = ∑ j, hits y (shift hp k (P j)) := by
    unfold chartCarry
    apply Finset.sum_congr rfl
    intro j hj
    rw [hh, hits_injective (shift_all_injective hp k)]
  have rightLast : wind k (F (shift hp 1 i)) =
      ∑ j : Fin k, hits y (shift hp j.val (root hp)) := by
    rw [wind_terminal_sum, hh]
  rw [leftFirst, leftSecond, rightFirst, rightMiddle, rightLast]
  rw [Fin.sum_univ_succ (f := fun j => hits y (F (P j))),
      Fin.sum_univ_succ (f := fun j => hits y (P j)),
      Fin.sum_univ_castSucc (f := fun j => hits y (shift hp k (P j)))]
  simp_rw [hLow, hChain, hLast]
  omega

/-- Exact conditional endpoint theorem. With the stated chart and phase data,
the resulting map is positive, purely displacement-periodic, and nonstandard. -/
theorem positive_periodic_from_chart {p k : Nat} (hp : 0 < p)
    (F : Fin p → Fin p) (P : Fin (k+1) → Fin p) (hF : Function.Injective F)
    (hPhase : ∀ i, F (F i) = shift hp k (F (shift hp 1 i)))
    (hFirst : P 0 = shift hp k (F (root hp)))
    (hChain : ∀ j : Fin k, P j.succ = shift hp k (P j.castSucc))
    (hLast : F (P 0) = shift hp k (P (Fin.last k)))
    (hLow : ∀ j : Fin k, F (P j.succ) = shift hp j.val (root hp))
    (hNonstandard : ∃ i, F i ≠ shift hp (k+1) i) :
    ∃ f : Nat → Nat,
      (∀ n, 1 ≤ n → 0 < f n ∧ f (f n) = f (n+1)+k ∧ f (n+p) = f n+p) ∧
      ∃ n, 1 ≤ n ∧ f n ≠ n+(k+1) := by
  let w := chartCarry F P
  let a := lift hp F w
  have hr := recurrence_lift hp F w hPhase
    (chart_carries hp F P hF hPhase hFirst hChain hLast hLow)
  refine ⟨positive a, ?_, ?_⟩
  · intro n hn
    exact ⟨positive_value a n, positive_relation hr n hn,
      positive_period (periodic_lift hp F w) n hn⟩
  · obtain ⟨i, hi⟩ := hNonstandard
    exact ⟨i.val+1, by omega, nonstandard_lift hp F w i hi⟩

end RecurrenceFormal.Chart

#print axioms RecurrenceFormal.Chart.wind_terminal_sum
#print axioms RecurrenceFormal.Chart.chart_carries
#print axioms RecurrenceFormal.Chart.positive_periodic_from_chart

