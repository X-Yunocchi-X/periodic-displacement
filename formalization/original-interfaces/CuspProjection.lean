import Mathlib.Tactic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Finite.Basic

/-! Combinatorial dyadic paths and projection of shallow cusped paths.
No classification of geodesics is postulated; the shallow-geodesic
condition is an explicit input for applying the new avoidance implication. -/
namespace RecurrenceFormal.CuspProjection

universe u
variable {V : Type u}

inductive Path (R : V → V → Prop) : V → V → ℕ → Prop where
  | nil (x : V) : Path R x x 0
  | cons {x y z : V} {n : ℕ} : R x y → Path R y z n → Path R x z (n+1)

theorem Path.append {R : V → V → Prop} {x y z : V} {a b : ℕ}
    (p : Path R x y a) (q : Path R y z b) : Path R x z (a+b) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih =>
    rw [Nat.succ_add]
    exact .cons h (ih q)

theorem Path.single {R : V → V → Prop} {x y : V}
    (h : R x y) : Path R x y 1 := .cons h (.nil _)

variable {G : Type*} [Group G]

/-- One cyclic horoball. A horizontal edge of depth r spans at most
2^r steps of the cyclic base, encoded by a signed exponent. -/
inductive Horoball (t : G) : G × ℕ → G × ℕ → Prop where
  | up (g : G) (n : ℕ) : Horoball t (g,n) (g,n+1)
  | down (g : G) (n : ℕ) : Horoball t (g,n+1) (g,n)
  | across (g : G) (n : ℕ) (i : ℤ) (h : i.natAbs ≤ 2^n) :
      Horoball t (g,n) (g*t^i,n)

theorem rise (t g : G) (n : ℕ) : Path (Horoball t) (g,0) (g,n) n := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact ih.append (.single (.up g n))

theorem descend (t g : G) (n : ℕ) : Path (Horoball t) (g,n) (g,0) n := by
  induction n with
  | zero => exact .nil _
  | succ n ih => exact .cons (.down g n) ih

theorem nat_le_power_two (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < (2 : ℕ)^n := by positivity
    rw [pow_succ]
    omega

/-- An explicit walk for the subsequence with exponent j*2^n,
not an assumed logarithmic asymptotic. -/
theorem dyadic_horoball_walk (t g : G) (j : ℤ) (n : ℕ) :
    Path (Horoball t) (g,0) (g*t^(j*(2:ℤ)^n),0) (2*n+2*j.natAbs+1) := by
  let d := n+j.natAbs
  have hb : (j*(2:ℤ)^n).natAbs ≤ 2^d := by
    rw [Int.natAbs_mul, Int.natAbs_pow]
    change j.natAbs * 2^n ≤ 2^(n+j.natAbs)
    rw [pow_add, mul_comm j.natAbs (2^n)]
    exact Nat.mul_le_mul_left _ (nat_le_power_two _)
  have hwalk := ((rise t g d).append (.single (Horoball.across g d _ hb))).append
    (descend t (g*t^(j*(2:ℤ)^n)) d)
  convert hwalk using 1
  dsimp [d]
  omega

/-- The finite case retains the original excursion length and records
coset membership, without assuming a bound on the output word length. -/
inductive Piece (t : G) (finiteFamily : Set (Subgroup G))
    (d : G → G → ℕ) (M : ℕ) : G → G → ℕ → Prop where
  | ground (g h : G) : d g h ≤ 1 → Piece t finiteFamily d M g h 1
  | vertical (g : G) : Piece t finiteFamily d M g g 1
  | horizontal (g : G) (depth : ℕ) (i : ℤ) :
      depth ≤ M → i.natAbs ≤ 2^depth → Piece t finiteFamily d M g (g*t^i) 1
  | finite (P : Subgroup G) (g h : G) (n : ℕ) :
      P ∈ finiteFamily → g⁻¹ * h ∈ P → Piece t finiteFamily d M g h (n+1)

inductive Pieces (t : G) (finiteFamily : Set (Subgroup G))
    (d : G → G → ℕ) (M : ℕ) : G → G → ℕ → Prop where
  | nil (x : G) : Pieces t finiteFamily d M x x 0
  | cons {x y z : G} {m n : ℕ} :
      Piece t finiteFamily d M x y m → Pieces t finiteFamily d M y z n →
      Pieces t finiteFamily d M x z (m+n)

theorem project_bound (t : G) (finiteFamily : Set (Subgroup G))
    (d : G → G → ℕ) (M B D : ℕ)
    (self : ∀ x, d x x = 0)
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (cyclic : ∀ g (i : ℤ), d g (g*t^i) ≤ B*i.natAbs)
    (finiteDiam : ∀ P ∈ finiteFamily, ∀ g h, g⁻¹*h ∈ P → d g h ≤ D)
    {x y : G} {n : ℕ} (p : Pieces t finiteFamily d M x y n) :
    d x y ≤ (1+B*2^M+D)*n := by
  let C := 1+B*2^M+D
  have edge {x y : G} {k : ℕ} (e : Piece t finiteFamily d M x y k) : d x y ≤ C*k := by
    cases e with
    | ground g h he => simp only [mul_one]; dsimp [C]; omega
    | vertical g => simp only [self, mul_one]; omega
    | horizontal g depth i hM hi =>
      simp only [mul_one]
      have hp : (2:ℕ)^depth ≤ 2^M := Nat.pow_le_pow_right (by decide) hM
      have hh := (cyclic x i).trans (Nat.mul_le_mul_left B (hi.trans hp))
      dsimp [C]
      omega
    | finite P g h n hP hm =>
      calc d x y ≤ D := finiteDiam P hP x y hm
        _ ≤ C := by dsimp [C]; omega
        _ ≤ C*(n+1) := by
          have e : 1 ≤ n+1 := by omega
          simpa only [mul_one] using Nat.mul_le_mul_left C e
  change d x y ≤ C*n
  induction p with
  | nil x => simp [self]
  | @cons x y z m n head tail ih =>
    rw [Nat.mul_add]
    exact (triangle x y z).trans (Nat.add_le_add (edge head) ih)

theorem no_affine_bound_for_dyadic (a b : ℕ) :
    ¬ ∀ k : ℕ, 2^k ≤ a*k+b := by
  intro all
  let m := 2*a+b+2
  have hm : m ≤ 2^m := nat_le_power_two m
  have hh := all (m+m)
  rw [pow_add] at hh
  have hs := Nat.mul_le_mul hm hm
  have hb₁ : b+1 ≤ m := by dsimp [m]; omega
  have hb₂ : 2*a+1 ≤ m := by dsimp [m]; omega
  have h₁ := Nat.mul_le_mul_right m hb₂
  have h₂ : (2*a+1)*m = a*(m+m)+m := by ring
  rw [h₂] at h₁
  omega

/-- The original post-filling contradiction. Inputs distinguish the output
of the shallow-geodesic comparison, the explicit dyadic upper bound in the
ambient cusped graph, and the usual cyclic word-metric lower bound. -/
theorem excludes_accidental_power (t : G) (H : Subgroup G)
    (dist cusp : G → G → ℕ) (family : Set (Subgroup G)) (M B D : ℕ)
    (self : ∀ x, dist x x = 0)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (cyclic : ∀ g (i : ℤ), dist g (g*t^i) ≤ B*i.natAbs)
    (finiteDiam : ∀ P ∈ family, ∀ g h, g⁻¹*h ∈ P → dist g h ≤ D)
    (geodesic : ∀ h ∈ H, Pieces t family dist M 1 h (cusp 1 h))
    (upper : ∀ g : G, ∀ j : ℤ, ∃ c : ℕ,
      ∀ n : ℕ, cusp 1 (g*t^(j*(2:ℤ)^n)*g⁻¹) ≤ 2*n+c)
    (lower : ∀ g : G, ∀ j : ℤ, j ≠ 0 → ∃ d e : ℕ,
      ∀ n : ℕ, 2^n ≤ d*dist 1 (g*t^(j*(2:ℤ)^n)*g⁻¹)+e)
    (g : G) (j : ℤ) (hj : j ≠ 0) : g*t^j*g⁻¹ ∉ H := by
  intro hin
  obtain ⟨c,hc⟩ := upper g j
  obtain ⟨d,e,he⟩ := lower g j hj
  let C := 1+B*2^M+D
  apply no_affine_bound_for_dyadic (d*C*2) (d*C*c+e)
  intro n
  let h := g*t^(j*(2:ℤ)^n)*g⁻¹
  have hpower : h = (g*t^j*g⁻¹)^((2:ℤ)^n) := by
    dsimp [h]
    rw [zpow_mul]
    exact conj_zpow.symm
  have hH : h ∈ H := hpower ▸ H.zpow_mem hin _
  have hp := project_bound t family dist M B D self triangle cyclic finiteDiam (geodesic h hH)
  change dist 1 h ≤ C*cusp 1 h at hp
  have hh : dist 1 h ≤ C*(2*n+c) := hp.trans (Nat.mul_le_mul_left _ (hc n))
  calc 2^n ≤ d*dist 1 h+e := he n
    _ ≤ d*(C*(2*n+c))+e := Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _
    _ = (d*C*2)*n+(d*C*c+e) := by ring

end RecurrenceFormal.CuspProjection

#print axioms RecurrenceFormal.CuspProjection.dyadic_horoball_walk
#print axioms RecurrenceFormal.CuspProjection.project_bound
#print axioms RecurrenceFormal.CuspProjection.excludes_accidental_power
