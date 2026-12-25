import Lean

/-! Independent exact postcondition checker for the two fixed small relative
cores. Tables are taken from the archived exact closure program; this does
not assert that any CAT(0), quasiconvexity, or filling theorem is formalized. -/

namespace RecurrenceFormal.GeometryCertificates

structure Slot where
  incoming : Bool
  coord : Int
  line : Nat
  other : Int
  deriving DecidableEq, BEq, Repr, Inhabited

abbrev Graph := Array (List Slot)
abbrev Point := Nat × Int
abbrev Germ := Bool × Int

def atSlot (G : Graph) (v : Nat) (g : Germ) : Option Point :=
  (G[v]!.find? fun a => a.incoming == g.1 && a.coord == g.2).map
    (fun a => (a.line, a.other))

def near (k : Int) (g : Germ) : List Germ :=
  let d := if g.1 then k else 1
  [(g.1,g.2+d), (g.1,g.2-d), (!g.1,g.2)]

def twoClosed (G : Graph) (k : Int) (v : Nat) (g : Germ) : Bool :=
  (near k g).all fun m =>
    if (near k m).any (fun e => e != g && (atSlot G v e).isSome) then
      (atSlot G v m).isSome
    else true

def thirdClosed (G : Graph) (k : Int) (v : Nat) (a : Slot) : Bool :=
  let p := a.coord
  let y : Point := (a.line,a.other)
  if a.incoming then
    match atSlot G v (true,p+k) with
    | none => true
    | some z => atSlot G y.1 (false,y.2-1) == some z
  else
    (match atSlot G v (false,p+1) with
     | none => true
     | some z => atSlot G y.1 (false,y.2) == some (z.1,z.2+k)) &&
    (match atSlot G v (true,p) with
     | none => true
     | some z => atSlot G z.1 (false,z.2+1) == some (y.1,y.2-k))

def validLine (G : Graph) (k : Int) (v : Nat) : Bool :=
  let slots := G[v]!
  let keys := slots.map (fun a => (a.incoming,a.coord))
  (keys.eraseDups.length == keys.length) &&
    slots.all fun a =>
      a.line < G.size &&
      atSlot G a.line (!a.incoming,a.other) == some (v,a.coord) &&
      twoClosed G k v (a.incoming,a.coord) &&
      thirdClosed G k v a

def validTable (G : Graph) (k : Int) : Bool :=
  (List.range G.size).all (validLine G k)

inductive Move where
  | step (d : Int)
  | forward | backward
  deriving Inhabited

def walk (G : Graph) (w : List Move) (x : Point) : Option Point :=
  match w with
  | [] => some x
  | .step d :: w' => walk G w' (x.1,x.2+d)
  | .forward :: w' => (atSlot G x.1 (false,x.2)).bind (walk G w')
  | .backward :: w' => (atSlot G x.1 (true,x.2)).bind (walk G w')

def seeds (k : Nat) : List (List Move) :=
   [.forward, .step k, .forward, .step (-(k : Int)*(k+2)), .backward] ::
   (List.range k).map (fun (j : Nat) =>
     [.forward, .step ((j+2)*k : Int), .forward, .step (-(j : Int))])

def terminalWords (k : Nat) : List (List Move) :=
  (List.range (k+1)).flatMap fun (j : Nat) =>
    [[.forward, .step ((j+1)*k : Int)],
     [.forward, .step ((j+1)*k : Int), .forward]]

def terminalLabels (G : Graph) (k : Nat) : List (Option Point) :=
  (terminalWords k).map (fun w => walk G w (0,0))

def checked (G : Graph) (k : Nat) : Bool :=
  let terminals := terminalLabels G k
  validTable G k &&
    (seeds k).all (fun w => walk G w (0,0) == some (0,0)) &&
    terminals.all Option.isSome &&
    terminals.eraseDups.length == 2*(k+1)

def graph3 : Graph := #[
  [⟨false, 0, 1, 0⟩, ⟨true, 0, 1, 6⟩, ⟨true, 1, 1, 9⟩, ⟨true, 2, 1, 12⟩, ⟨false, 1, 7, 0⟩, ⟨false, 2, 8, 0⟩, ⟨true, -1, 9, 2⟩, ⟨false, -1, 9, 0⟩, ⟨true, -3, 10, 1⟩, ⟨true, 4, 11, 0⟩, ⟨true, -2, 12, 1⟩, ⟨true, 5, 13, 0⟩, ⟨false, -2, 15, 0⟩, ⟨false, -3, 16, 0⟩],
  [⟨true, 0, 0, 0⟩, ⟨false, 3, 1, 15⟩, ⟨true, 15, 1, 3⟩, ⟨false, 6, 0, 0⟩, ⟨false, 9, 0, 1⟩, ⟨false, 12, 0, 2⟩, ⟨false, 7, 1, -3⟩, ⟨true, -3, 1, 7⟩, ⟨false, 10, 7, -3⟩, ⟨true, 3, 9, 0⟩, ⟨true, 12, 9, 1⟩, ⟨true, 6, 10, 0⟩, ⟨false, 8, 11, 0⟩, ⟨true, 9, 12, 0⟩, ⟨false, 11, 13, 0⟩, ⟨false, 0, 7, 3⟩, ⟨false, 13, 8, -3⟩, ⟨false, -3, 11, 3⟩],
  [],
  [],
  [],
  [],
  [],
  [⟨true, 0, 0, 1⟩, ⟨true, -3, 1, 10⟩, ⟨true, 3, 1, 0⟩, ⟨false, 0, 8, 3⟩, ⟨false, -3, 13, 3⟩],
  [⟨true, 0, 0, 2⟩, ⟨true, -3, 1, 13⟩, ⟨true, 3, 7, 0⟩],
  [⟨false, 0, 1, 3⟩, ⟨false, 1, 1, 12⟩, ⟨false, 2, 0, -1⟩, ⟨true, 0, 0, -1⟩, ⟨false, 3, 9, -3⟩, ⟨true, -3, 9, 3⟩, ⟨false, -1, 10, 0⟩, ⟨true, 1, 12, -1⟩, ⟨true, 3, 15, 0⟩, ⟨true, -6, 15, 1⟩],
  [⟨false, 0, 1, 6⟩, ⟨false, 1, 0, -3⟩, ⟨true, 0, 9, -1⟩, ⟨false, -1, 12, 0⟩, ⟨false, 2, 16, -3⟩],
  [⟨true, 0, 1, 8⟩, ⟨false, 0, 0, 4⟩, ⟨true, 3, 1, -3⟩],
  [⟨false, 0, 1, 9⟩, ⟨false, 1, 0, -2⟩, ⟨false, -1, 9, 1⟩, ⟨true, 0, 10, -1⟩, ⟨false, 2, 15, -3⟩],
  [⟨true, 0, 1, 11⟩, ⟨false, 0, 0, 5⟩, ⟨true, 3, 7, -3⟩],
  [],
  [⟨true, 0, 0, -2⟩, ⟨true, -3, 12, 2⟩, ⟨false, 0, 9, 3⟩, ⟨false, 1, 9, -6⟩, ⟨true, 3, 16, 0⟩],
  [⟨true, 0, 0, -3⟩, ⟨true, -3, 10, 2⟩, ⟨false, 0, 15, 3⟩]
]

def graph4 : Graph := #[
  [⟨false, 0, 1, 0⟩, ⟨true, 0, 1, 8⟩, ⟨true, 1, 1, 12⟩, ⟨true, 2, 1, 16⟩, ⟨true, 3, 1, 20⟩, ⟨false, 1, 8, 0⟩, ⟨false, 2, 9, 0⟩, ⟨false, 3, 10, 0⟩, ⟨true, -1, 11, 2⟩, ⟨false, -1, 11, 0⟩, ⟨true, -4, 12, 1⟩, ⟨true, -3, 13, 1⟩, ⟨true, -2, 14, 1⟩, ⟨false, -2, 16, 0⟩, ⟨false, -3, 17, 0⟩, ⟨false, -4, 18, 0⟩],
  [⟨true, 0, 0, 0⟩, ⟨false, 4, 1, 24⟩, ⟨true, 24, 1, 4⟩, ⟨false, 8, 0, 0⟩, ⟨false, 12, 0, 1⟩, ⟨false, 16, 0, 2⟩, ⟨false, 20, 0, 3⟩, ⟨false, 9, 1, -4⟩, ⟨true, -4, 1, 9⟩, ⟨false, 13, 8, -4⟩, ⟨true, 4, 11, 0⟩, ⟨true, 20, 11, 1⟩, ⟨true, 8, 12, 0⟩, ⟨true, 12, 13, 0⟩, ⟨true, 16, 14, 0⟩, ⟨false, 0, 8, 4⟩, ⟨false, 17, 9, -4⟩, ⟨false, 21, 10, -4⟩],
  [],
  [],
  [],
  [],
  [],
  [],
  [⟨true, 0, 0, 1⟩, ⟨true, -4, 1, 13⟩, ⟨true, 4, 1, 0⟩, ⟨false, 0, 9, 4⟩],
  [⟨true, 0, 0, 2⟩, ⟨true, -4, 1, 17⟩, ⟨true, 4, 8, 0⟩, ⟨false, 0, 10, 4⟩],
  [⟨true, 0, 0, 3⟩, ⟨true, -4, 1, 21⟩, ⟨true, 4, 9, 0⟩],
  [⟨false, 0, 1, 4⟩, ⟨false, 1, 1, 20⟩, ⟨false, 2, 0, -1⟩, ⟨true, 0, 0, -1⟩, ⟨false, 3, 11, -4⟩, ⟨true, -4, 11, 3⟩, ⟨false, -1, 12, 0⟩, ⟨true, 1, 14, -1⟩, ⟨true, 4, 16, 0⟩, ⟨false, 4, 19, 0⟩, ⟨false, -4, 19, 4⟩],
  [⟨false, 0, 1, 8⟩, ⟨false, 1, 0, -4⟩, ⟨true, 0, 11, -1⟩, ⟨false, -1, 13, 0⟩, ⟨false, 2, 18, -4⟩],
  [⟨false, 0, 1, 12⟩, ⟨false, 1, 0, -3⟩, ⟨true, 0, 12, -1⟩, ⟨false, -1, 14, 0⟩, ⟨false, 2, 17, -4⟩],
  [⟨false, 0, 1, 16⟩, ⟨false, 1, 0, -2⟩, ⟨false, -1, 11, 1⟩, ⟨true, 0, 13, -1⟩, ⟨false, 2, 16, -4⟩],
  [],
  [⟨true, 0, 0, -2⟩, ⟨true, -4, 14, 2⟩, ⟨false, 0, 11, 4⟩, ⟨true, 4, 17, 0⟩, ⟨false, 1, 19, -4⟩],
  [⟨true, 0, 0, -3⟩, ⟨true, -4, 13, 2⟩, ⟨false, 0, 16, 4⟩, ⟨true, 4, 18, 0⟩],
  [⟨true, 0, 0, -4⟩, ⟨false, 0, 17, 4⟩, ⟨true, -4, 12, 2⟩],
  [⟨true, 0, 11, 4⟩, ⟨true, 4, 11, -4⟩, ⟨true, -4, 16, 1⟩]
]


theorem k3_checked : checked graph3 3 = true := by decide
theorem k4_checked : checked graph4 4 = true := by decide

theorem k3_terminal_labels : terminalLabels graph3 3 =
    [some (1,3),some (1,15),some (1,6),some (0,0),
      some (1,9),some (0,1),some (1,12),some (0,2)] := by decide

theorem k4_terminal_labels : terminalLabels graph4 4 =
    [some (1,4),some (1,24),some (1,8),some (0,0),some (1,12),
      some (0,1),some (1,16),some (0,2),some (1,20),some (0,3)] := by decide

namespace ConstantTwoRadiusOne

/-- Positive T-arrow list in the archived 114-vertex radius-one hull. The hull
construction and its geometric completeness are not a Lean assertion here. -/
def arrows : List (Nat × Option Nat) := [(0,some 15), (1,some 2), (2,some 3), (3,some 9), (4,some 106), (5,some 4), (6,some 5), (7,some 6), (8,some 7), (9,some 8), (15,some 35), (30,some 118), (31,some 129), (34,some 116), (35,some 47), (38,some 0), (40,some 41), (41,some 52), (42,some 46), (43,some 149), (45,some 69), (46,some 1), (47,some 163), (48,some 45), (49,some 31), (50,some 40), (52,some 66), (54,some 177), (55,some 54), (56,some 30), (64,some 48), (65,some 79), (66,some 91), (67,some 38), (69,some 84), (72,some 65), (74,some 50), (76,some 212), (78,some 228), (79,some 231), (84,some 242), (85,some 97), (86,some 222), (87,some 74), (90,some 76), (91,some 271), (93,some 277), (94,some 78), (95,some 90), (97,some 265), (99,none), (102,none), (105,none), (106,some 120), (110,some 122), (111,none), (116,some 99), (118,some 105), (120,none), (122,some 34), (124,some 43), (129,none), (132,some 56), (134,none), (140,some 144), (144,some 134), (146,some 42), (149,none), (155,some 146), (157,some 200), (158,none), (162,none), (163,none), (167,none), (168,some 49), (173,none), (175,some 158), (177,none), (183,some 198), (184,some 55), (190,none), (198,none), (200,some 162), (202,some 64), (205,some 224), (208,some 67), (212,none), (213,none), (216,some 72), (222,none), (224,none), (228,none), (231,none), (232,none), (236,some 94), (238,some 86), (240,some 87), (242,none), (246,some 85), (250,none), (256,none), (263,some 246), (265,none), (266,none), (271,none), (275,none), (277,some 305), (278,some 93), (284,none), (290,none), (291,some 95), (296,some 291), (299,none), (305,none)]

def next (x : Nat) : Option Nat :=
  (arrows.find? fun e => e.1 == x).bind Prod.snd

def walkT (x : Nat) : Nat → Option Nat
  | 0 => some x
  | n+1 => (walkT x n).bind next

theorem deadAfter (x n : Nat) (h : walkT x n = none) (j : Nat) :
    walkT x (n+j) = none := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Nat.add_succ, walkT, ih]; rfl

theorem rootShort : ∀ n : Fin 5, walkT 0 n.val ≠ some 1 := by decide
theorem fShort : ∀ n : Fin 11, walkT 1 n.val ≠ some 0 := by decide

theorem rootStops : walkT 0 5 = none := by decide
theorem fStops : walkT 1 11 = none := by decide

theorem noRootToF (n : Nat) : walkT 0 n ≠ some 1 := by
  by_cases h : n < 5
  · exact rootShort ⟨n,h⟩
  · have hh : 5 + (n - 5) = n := by omega
    rw [← hh, deadAfter _ _ rootStops]; decide

theorem noFToRoot (n : Nat) : walkT 1 n ≠ some 0 := by
  by_cases h : n < 11
  · exact fShort ⟨n,h⟩
  · have hh : 11 + (n - 11) = n := by omega
    rw [← hh, deadAfter _ _ fStops]; decide

end ConstantTwoRadiusOne

end RecurrenceFormal.GeometryCertificates

#print axioms RecurrenceFormal.GeometryCertificates.k3_checked
#print axioms RecurrenceFormal.GeometryCertificates.k4_checked

#print axioms RecurrenceFormal.GeometryCertificates.ConstantTwoRadiusOne.noRootToF
#print axioms RecurrenceFormal.GeometryCertificates.ConstantTwoRadiusOne.noFToRoot

