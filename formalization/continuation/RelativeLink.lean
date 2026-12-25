import CurvatureArithmetic
import Mathlib.Combinatorics.SimpleGraph.Girth

/-! The uniform positive/negative integer link of NC01. The only finite check
is of symbolic step words of length at most six, whose displacements are
in Z² before the parameter k is substituted. It is not a finite-k search. -/
namespace RecurrenceFormal.RelativeLink

inductive Side
  | positive
  | negative
  deriving DecidableEq, Repr

inductive Step
  | up
  | down
  | rung
  deriving DecidableEq, Repr

def Side.flip : Side → Side
  | .positive => .negative
  | .negative => .positive

def Step.reverse : Step → Step
  | .up => .down
  | .down => .up
  | .rung => .rung

abbrev Vertex := Side × Int

def stride (k : Nat) : Side → Int
  | .positive => 1
  | .negative => k

def move (k : Nat) (d : Step) : Vertex → Vertex
  | (s, i) => match d with
    | .up => (s, i+stride k s)
    | .down => (s, i-stride k s)
    | .rung => (s.flip, i)

theorem undo_move (k : Nat) (d : Step) (x : Vertex) :
    move k d.reverse (move k d x) = x := by
  rcases x with ⟨s,i⟩
  cases s <;> cases d <;> simp [move, stride, Side.flip, Step.reverse]

theorem step_not_loop {k : Nat} (hk : 0<k) (d : Step) (x : Vertex) :
    move k d x ≠ x := by
  rcases x with ⟨s,i⟩
  have hp : (0 : Int) < k := by exact_mod_cast hk
  cases s <;> cases d <;> simp [move, stride, Side.flip, hp.ne', hk.ne']

/-- Exact link graph with positive stride 1, negative stride k and rungs of
zero gauge offset. This is defined on the entire integer link, not a truncation. -/
def graph (k : Nat) (hk : 0<k) : SimpleGraph Vertex where
  Adj x y := ∃ d, move k d x = y
  symm := by
    rintro x y ⟨d, rfl⟩
    exact ⟨d.reverse, undo_move k d x⟩
  loopless := by
    rintro x ⟨d, hd⟩
    exact step_not_loop hk d x hd

theorem pos_adj {k : Nat} (hk : 0<k) (i j : Int) :
    (graph k hk).Adj (.positive,i) (.positive,j) ↔ j = i+1 ∨ j = i-1 := by
  change (∃ d, move k d (.positive,i) = (.positive,j)) ↔ _
  constructor
  · rintro ⟨d, hd⟩
    cases d <;> simp [move, stride, Side.flip] at hd
    · exact Or.inl hd.symm
    · exact Or.inr hd.symm
  · rintro (rfl | rfl)
    · exact ⟨.up, rfl⟩
    · exact ⟨.down, rfl⟩

theorem neg_adj {k : Nat} (hk : 0<k) (i j : Int) :
    (graph k hk).Adj (.negative,i) (.negative,j) ↔ j = i+k ∨ j = i-k := by
  change (∃ d, move k d (.negative,i) = (.negative,j)) ↔ _
  constructor
  · rintro ⟨d, hd⟩
    cases d <;> simp [move, stride, Side.flip] at hd
    · exact Or.inl hd.symm
    · exact Or.inr hd.symm
  · rintro (rfl | rfl)
    · exact ⟨.up, rfl⟩
    · exact ⟨.down, rfl⟩

theorem cross_adj {k : Nat} (hk : 0<k) (i j : Int) :
    (graph k hk).Adj (.positive,i) (.negative,j) ↔ i = j := by
  change (∃ d, move k d (.positive,i) = (.negative,j)) ↔ _
  constructor
  · rintro ⟨d, hd⟩
    cases d <;> simp [move, stride, Side.flip] at hd
    exact hd
  · rintro rfl
    exact ⟨.rung, rfl⟩

structure Profile where
  side : Side
  a : Int
  b : Int
  posCount : Nat
  negCount : Nat
  rungCount : Nat
  deriving Repr

def initial (s : Side) : Profile := ⟨s,0,0,0,0,0⟩

def update (p : Profile) (d : Step) : Profile :=
  match d, p.side with
  | .up, .positive => { p with a := p.a+1, posCount := p.posCount+1 }
  | .down, .positive => { p with a := p.a-1, posCount := p.posCount+1 }
  | .up, .negative => { p with b := p.b+1, negCount := p.negCount+1 }
  | .down, .negative => { p with b := p.b-1, negCount := p.negCount+1 }
  | .rung, s => { p with side := s.flip, rungCount := p.rungCount+1 }

def run (w : List Step) (p : Profile) : Profile := w.foldl update p

def realize (k : Nat) (i : Int) (p : Profile) : Vertex := (p.side, i+p.a+(k : Int)*p.b)

def walk (k : Nat) (w : List Step) (x : Vertex) : Vertex :=
  w.foldl (fun x d => move k d x) x

theorem realize_update (k : Nat) (i : Int) (p : Profile) (d : Step) :
    realize k i (update p d) = move k d (realize k i p) := by
  rcases p with ⟨s,a,b,np,nn,nr⟩
  cases s <;> cases d <;> simp [realize, update, move, stride] <;> ring

theorem realize_run (k : Nat) (i : Int) (p : Profile) (w : List Step) :
    realize k i (run w p) = walk k w (realize k i p) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    change realize k i (run w (update p a)) = walk k w (move k a (realize k i p))
    rw [ih, realize_update]

theorem realize_initial (k : Nat) (i : Int) (s : Side) :
    realize k i (initial s) = (s,i) := by simp [realize, initial]

def nSteps (p : Profile) : Nat := p.posCount+p.negCount+p.rungCount

theorem nSteps_update (p : Profile) (a : Step) : nSteps (update p a) = nSteps p+1 := by
  rcases p with ⟨s,a',b,np,nn,nr⟩
  cases s <;> cases a <;> simp [nSteps, update] <;> omega

theorem nSteps_run (w : List Step) (p : Profile) :
    nSteps (run w p) = nSteps p+w.length := by
  induction w generalizing p with
  | nil => simp [run]
  | cons a w ih =>
    change nSteps (run w (update p a)) = nSteps p+(w.length+1)
    rw [ih, nSteps_update]
    omega

def noBack : List Step → Bool
  | a::b::w => (!decide (b = a.reverse)) && noBack (b::w)
  | _ => true

/-- The final-to-initial test is part of reducedness. In particular the empty
word is not a cyclically non-backtracking closed circuit. -/
def cyclicReduced (w : List Step) : Bool :=
  match w with
  | [] => false
  | a::tail => noBack ((a::tail) ++ [a])

def alphabet : List Step := [.up,.down,.rung]

def words : Nat → List (List Step)
  | 0 => [[]]
  | n+1 => alphabet.flatMap (fun d => (words n).map (fun w => d::w))

def shortWords : List (List Step) := (List.range 7).flatMap words

theorem mem_words (w : List Step) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons a w ih =>
    apply List.mem_flatMap.mpr
    refine ⟨a, ?_, List.mem_map.mpr ⟨w,ih,rfl⟩⟩
    cases a <;> simp [alphabet]

theorem mem_shortWords (w : List Step) (h : w.length ≤ 6) : w ∈ shortWords :=
  List.mem_flatMap.mpr ⟨w.length, List.mem_range.mpr (by omega), mem_words w⟩

/-- Necessary for symbolic a+k b=0 for an unknown k≥3. -/
def mayClose (p : Profile) : Prop :=
  (p.a = 0 ∧ p.b = 0) ∨ (p.b ≠ 0 ∧ 3*p.b.natAbs ≤ p.a.natAbs)

instance (p : Profile) : Decidable (mayClose p) := inferInstanceAs
  (Decidable ((p.a = 0 ∧ p.b = 0) ∨ (p.b ≠ 0 ∧ 3*p.b.natAbs ≤ p.a.natAbs)))

def flat (p : Profile) (w : List Step) : Prop :=
  w.length = 6 ∧ p.posCount = 3 ∧ p.negCount = 1 ∧ p.rungCount = 2 ∧
    p.a.natAbs = 3 ∧ p.b.natAbs = 1

instance (p : Profile) (w : List Step) : Decidable (flat p w) := inferInstanceAs
  (Decidable (w.length = 6 ∧ p.posCount = 3 ∧ p.negCount = 1 ∧ p.rungCount = 2 ∧
    p.a.natAbs = 3 ∧ p.b.natAbs = 1))

def passes (s : Side) (w : List Step) : Bool :=
  let p := run w (initial s)
  !(cyclicReduced w && decide (p.side = s) && decide (mayClose p)) || decide (flat p w)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Exhaustive structural check of all signed step words that can have
length <=6. The state has two independent integral offsets; no k is supplied. -/
theorem symbolic_short_check :
    ([Side.positive,Side.negative].all fun s => shortWords.all (passes s)) = true := by
  decide

theorem flat_of_short (s : Side) (w : List Step) (hshort : w.length ≤ 6)
    (hred : cyclicReduced w = true)
    (hs : (run w (initial s)).side = s)
    (ha : mayClose (run w (initial s))) : flat (run w (initial s)) w := by
  have hmem : s ∈ [Side.positive,Side.negative] := by cases s <;> simp
  have hh := List.all_eq_true.mp
    (List.all_eq_true.mp symbolic_short_check s hmem) w (mem_shortWords w hshort)
  simpa [passes, hred, hs, ha] using hh

theorem abs_of_closed {k : Nat} {p : Profile}
    (h : p.a + (k : Int)*p.b = 0) : p.a.natAbs = k*p.b.natAbs := by
  have hh : p.a = -((k : Int)*p.b) := by omega
  calc
    p.a.natAbs = (-((k : Int)*p.b)).natAbs := congrArg Int.natAbs hh
    _ = k*p.b.natAbs := by simp [Int.natAbs_mul]

theorem mayClose_of_closed {k : Nat} (hk : 3≤k) {p : Profile}
    (h : p.a + (k : Int)*p.b = 0) : mayClose p := by
  by_cases hb : p.b = 0
  · left
    simp [hb] at h
    exact ⟨h,hb⟩
  · right
    exact ⟨hb, abs_of_closed h ▸ Nat.mul_le_mul_right _ hk⟩

/-- Exact uniform short-circuit theorem. It already treats non-backtracking
walks, a stronger statement than excluding short simple cycles. -/
theorem short_closed_walk {k : Nat} (hk : 3≤k) (w : List Step) (x : Vertex)
    (hw : w.length ≤ 6) (hred : cyclicReduced w = true) (hclosed : walk k w x = x) :
    k = 3 ∧ flat (run w (initial x.1)) w := by
  let p := run w (initial x.1)
  have hh : realize k x.2 p = x := by
    rw [show p = run w (initial x.1) from rfl, realize_run, realize_initial]
    exact hclosed
  have hs : p.side = x.1 := congrArg Prod.fst hh
  have hg := congrArg Prod.snd hh
  change x.2 + p.a + (k : Int)*p.b = x.2 at hg
  have hz : p.a + (k : Int)*p.b = 0 := by omega
  have f : flat p w := flat_of_short x.1 w hw hred hs (mayClose_of_closed hk hz)
  have hc := abs_of_closed hz
  rw [f.2.2.2.2.1, f.2.2.2.2.2, Nat.mul_one] at hc
  exact ⟨hc.symm,f⟩

theorem girth_bound {k : Nat} (hk : 3≤k) (w : List Step) (x : Vertex)
    (hred : cyclicReduced w = true) (hclosed : walk k w x = x) :
    6 ≤ w.length ∧ (4≤k → 7≤w.length) := by
  constructor
  · by_contra h
    have hh : w.length ≤ 6 := by omega
    have h6 := (short_closed_walk hk w x hh hred hclosed).2.1
    omega
  · intro hk'
    by_contra h
    have hh : w.length ≤ 6 := by omega
    have h3 := (short_closed_walk hk w x hh hred hclosed).1
    omega

/-- The geometric link model provides exactly the interior-angle hypothesis
used by the existing disc arithmetic theorem. -/
theorem curvature_interface {k : Nat} (hk : 3≤k) (w : List Step) (x : Vertex)
    (hred : cyclicReduced w = true) (hclosed : walk k w x = x) :
    let p := run w (initial x.1)
    42 ≤ Curvature.angleUnits p.posCount p.negCount p.rungCount := by
  let p := run w (initial x.1)
  have hn : nSteps p = w.length := by simpa [p, nSteps, initial] using nSteps_run w (initial x.1)
  apply Curvature.interior_angle_bound
  by_cases h : w.length ≤ 6
  · right
    have f := (short_closed_walk hk w x h hred hclosed).2
    exact ⟨f.2.1, f.2.2.1, f.2.2.2.1⟩
  · left
    change 7 ≤ nSteps p
    omega

def stepEdges (k : Nat) (x : Vertex) : List Step → List (Sym2 Vertex)
  | [] => []
  | a::w => s(x, move k a x) :: stepEdges k (move k a x) w

theorem walk_cons (k : Nat) (x : Vertex) (a : Step) (w : List Step) :
    walk k (a::w) x = walk k w (move k a x) := rfl

theorem edges_append (k : Nat) (x : Vertex) (w z : List Step) :
    stepEdges k x (w++z) = stepEdges k x w ++ stepEdges k (walk k w x) z := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
      simp only [List.cons_append, stepEdges, walk_cons]
      rw [ih]

theorem not_reverse_of_edges_nodup (k : Nat) (x : Vertex) (a b : Step) (w : List Step)
    (hn : (stepEdges k x (a::b::w)).Nodup) : b ≠ a.reverse := by
  intro hh
  subst b
  change (s(x, move k a x) :: s(move k a x, move k a.reverse (move k a x)) :: _).Nodup at hn
  rw [undo_move] at hn
  have hn' := (List.nodup_cons.mp hn).1
  apply hn'
  apply List.mem_cons.mpr
  exact Or.inl Sym2.eq_swap

theorem noBack_of_edges_nodup (k : Nat) (x : Vertex) (w : List Step)
    (hn : (stepEdges k x w).Nodup) : noBack w = true := by
  induction w generalizing x with
  | nil => rfl
  | cons a tail ih =>
      cases tail with
      | nil => rfl
      | cons b w =>
          have hn' := not_reverse_of_edges_nodup k x a b w hn
          have ht : (stepEdges k (move k a x) (b::w)).Nodup := (List.nodup_cons.mp hn).2
          simp [noBack, hn', ih (move k a x) ht]

theorem cyclicReduced_of_trail {k : Nat} (hk : 0<k) (x : Vertex) (w : List Step)
    (hNon : w ≠ []) (hClosed : walk k w x = x) (hND : (stepEdges k x w).Nodup) :
    cyclicReduced w = true := by
  cases w with
  | nil => exact (hNon rfl).elim
  | cons a tail =>
    cases tail with
    | nil =>
        exact (step_not_loop hk a x hClosed).elim
    | cons b w =>
        have hHead := not_reverse_of_edges_nodup k x a b w hND
        have hEnd : walk k (b::w) (move k a x) = x := hClosed
        have hTail : (stepEdges k (move k a x) ((b::w) ++ [a])).Nodup := by
          rw [edges_append, hEnd]
          change (stepEdges k (move k a x) (b::w) ++ [s(x, move k a x)]).Nodup
          apply List.nodup_append_comm.mpr
          exact hND
        have hTail' := noBack_of_edges_nodup k (move k a x) ((b::w)++[a]) hTail
        rw [List.cons_append] at hTail'
        simpa [cyclicReduced, List.cons_append, noBack, hHead] using hTail'

/-- Every actual SimpleGraph walk has an exact signed-step labeling with the
same edges and length. -/
theorem exists_labeling {k : Nat} (hk : 0<k) {x y : Vertex} (p : (graph k hk).Walk x y) :
    ∃ w : List Step, walk k w x = y ∧ stepEdges k x w = p.edges ∧ w.length = p.length := by
  induction p with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | @cons x y z h p ih =>
      obtain ⟨d, hd⟩ := h
      obtain ⟨w, hw, he, hl⟩ := ih
      refine ⟨d::w, ?_, ?_, ?_⟩
      · rw [walk_cons, hd, hw]
      · rw [stepEdges, hd, he, SimpleGraph.Walk.edges_cons]
      · rw [List.length_cons, hl, SimpleGraph.Walk.length_cons]

theorem label_a_circuit {k : Nat} (hk : 0<k) {x : Vertex} (p : (graph k hk).Walk x x)
    (hc : p.IsCircuit) :
    ∃ w : List Step, walk k w x = x ∧ w.length = p.length ∧ cyclicReduced w = true := by
  obtain ⟨w, hw, he, hl⟩ := exists_labeling hk p
  have hne : w ≠ [] := by
    intro hh
    subst w
    have hp : p.length = 0 := hl.symm
    exact hc.ne_nil (SimpleGraph.Walk.length_eq_zero_iff.mp hp)
  have hn : (stepEdges k x w).Nodup := by
    rw [he]
    exact hc.edges_nodup
  exact ⟨w,hw,hl,cyclicReduced_of_trail hk x w hne hw hn⟩

theorem egirth_ge_six {k : Nat} (hk : 3≤k) :
    6 ≤ (graph k (by omega)).egirth := by
  rw [SimpleGraph.le_egirth]
  intro x p h
  obtain ⟨w, hw, hl, hred⟩ := label_a_circuit (by omega : 0<k) p h.isCircuit
  exact_mod_cast (hl ▸ (girth_bound hk w x hred hw).1)

theorem egirth_ge_seven {k : Nat} (hk : 4≤k) :
    7 ≤ (graph k (by omega)).egirth := by
  rw [SimpleGraph.le_egirth]
  intro x p h
  obtain ⟨w, hw, hl, hred⟩ := label_a_circuit (by omega : 0<k) p h.isCircuit
  exact_mod_cast (hl ▸ (girth_bound (by omega : 3≤k) w x hred hw).2 hk)

end RecurrenceFormal.RelativeLink

#print axioms RecurrenceFormal.RelativeLink.symbolic_short_check
#print axioms RecurrenceFormal.RelativeLink.girth_bound
#print axioms RecurrenceFormal.RelativeLink.egirth_ge_six
#print axioms RecurrenceFormal.RelativeLink.egirth_ge_seven
#print axioms RecurrenceFormal.RelativeLink.curvature_interface
