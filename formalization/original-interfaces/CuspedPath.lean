import FillingDescent

/-! A genuine cusped path model: the cyclic cusp and the finite peripheral
cusps are different vertex kinds. The finite family is indexed, and its
edges remain within the corresponding coset. A geodesic comparison to a
set with no positive distinguished depth then implies the shallow path
condition used in FillingDescent. -/
namespace RecurrenceFormal.CuspedPath

open CuspProjection
variable {G I : Type*} [Group G]

inductive Node (G I : Type*) where
  | base (g : G)
  | cyclic (g : G) (above : ℕ)
  | finite (i : I) (g : G) (above : ℕ)

def anchor : Node G I → G
  | .base g | .cyclic g _ | .finite _ g _ => g

def selectedDepth : Node G I → ℕ
  | .cyclic _ n => n+1
  | _ => 0

/-- Positive-depth indices start at zero but have actual depth n+1.
The indexed peripheral cost is its inner Cayley distance; the edge also
records same-coset membership. -/
inductive Edge (t : G) (P : I → Subgroup G) (d : G → G → ℕ)
    (pcost : I → G → G → ℕ) : Node G I → Node G I → Prop where
  | base (g h : G) : d g h ≤ 1 → Edge t P d pcost (.base g) (.base h)
  | cycIn (g : G) : Edge t P d pcost (.base g) (.cyclic g 0)
  | cycOut (g : G) : Edge t P d pcost (.cyclic g 0) (.base g)
  | cycUp (g : G) (n : ℕ) : Edge t P d pcost (.cyclic g n) (.cyclic g (n+1))
  | cycDown (g : G) (n : ℕ) : Edge t P d pcost (.cyclic g (n+1)) (.cyclic g n)
  | cycAcross (g : G) (n : ℕ) (j : ℤ) : j.natAbs ≤ 2^(n+1) →
      Edge t P d pcost (.cyclic g n) (.cyclic (g*t^j) n)
  | finIn (i : I) (g : G) : Edge t P d pcost (.base g) (.finite i g 0)
  | finOut (i : I) (g : G) : Edge t P d pcost (.finite i g 0) (.base g)
  | finUp (i : I) (g : G) (n : ℕ) : Edge t P d pcost (.finite i g n) (.finite i g (n+1))
  | finDown (i : I) (g : G) (n : ℕ) : Edge t P d pcost (.finite i g (n+1)) (.finite i g n)
  | finAcross (i : I) (g h : G) (n : ℕ) : g⁻¹*h ∈ P i → pcost i g h ≤ 2^(n+1) →
      Edge t P d pcost (.finite i g n) (.finite i h n)

variable {t : G} {P : I → Subgroup G} {d : G → G → ℕ} {pcost : I → G → G → ℕ}

theorem depth_step {x y : Node G I} (e : Edge t P d pcost x y) :
    selectedDepth x ≤ selectedDepth y + 1 := by
  cases e <;> simp [selectedDepth]

theorem depth_path {x y : Node G I} {n : ℕ} (p : Path (Edge t P d pcost) x y n) :
    selectedDepth x ≤ selectedDepth y + n := by
  induction p with
  | nil => simp
  | cons e _ ih =>
    have h := depth_step e
    omega

def Close (t : G) (P : I → Subgroup G) (d : G → G → ℕ) (pcost : I → G → G → ℕ)
    (M : ℕ) (S : Set (Node G I)) (x : Node G I) : Prop :=
  ∃ y ∈ S, ∃ n ≤ M, Path (Edge t P d pcost) x y n

theorem close_depth {M : ℕ} {S : Set (Node G I)}
    (zero : ∀ y ∈ S, selectedDepth y = 0)
    {x : Node G I} (h : Close t P d pcost M S x) : selectedDepth x ≤ M := by
  obtain ⟨y,hy,n,hn,p⟩ := h
  have hh := depth_path p
  rw [zero y hy,zero_add] at hh
  exact hh.trans hn

inductive Annotated (R : Node G I → Node G I → Prop) (property : Node G I → Prop) :
    Node G I → Node G I → ℕ → Prop where
  | nil {x} : property x → Annotated R property x x 0
  | cons {x y z n} :
      property x → R x y → Annotated R property y z n → Annotated R property x z (n+1)

theorem project_edge {M : ℕ} {x y : Node G I}
    (h : selectedDepth x ≤ M) (p : Edge t P d pcost x y) :
    Piece t (Set.range P) d M (anchor x) (anchor y) 1 := by
  cases p with
  | base g h e => exact .ground _ _ e
  | cycIn | cycOut | cycUp | cycDown | finIn | finOut | finUp | finDown =>
    exact .vertical _
  | cycAcross g n j hj => exact .horizontal g (n+1) j h hj
  | finAcross i g h n hp _ => exact .finite (P i) _ _ 0 (Set.mem_range_self i) hp

theorem project_annotated_path {M : ℕ} {S : Set (Node G I)}
    (zero : ∀ y ∈ S, selectedDepth y = 0)
    {x y : Node G I} {n : ℕ}
    (p : Annotated (Edge t P d pcost) (Close t P d pcost M S) x y n) :
    Pieces t (Set.range P) d M (anchor x) (anchor y) n := by
  induction p with
  | nil => exact .nil _
  | @cons x y z n hx e _ ih =>
    rw [Nat.add_comm n 1]
    exact .cons (project_edge (close_depth zero hx) e) ih

def cyclicEmbed : G × ℕ → Node G I
  | (g,0) => .base g
  | (g,n+1) => .cyclic g n

theorem cyclic_embed_edge (ground : ∀ g (i : ℤ), d g (g*t^i) ≤ i.natAbs)
    {x y : G × ℕ} (p : Horoball t x y) :
    Edge t P d pcost (cyclicEmbed x) (cyclicEmbed y) := by
  cases p with
  | up g n => cases n
              · exact .cycIn g
              · exact .cycUp g _
  | down g n => cases n
                · exact .cycOut g
                · exact .cycDown g _
  | across g n j hj => cases n
                       · exact .base _ _ ((ground g j).trans hj)
                       · exact .cycAcross g _ j hj

theorem actual_dyadic_path (ground : ∀ g (i : ℤ), d g (g*t^i) ≤ i.natAbs)
    (g : G) (j : ℤ) (n : ℕ) :
    Path (Edge t P d pcost) (.base g) (.base (g*t^(j*(2:ℤ)^n))) (2*n+2*j.natAbs+1) := by
  suffices bridge : ∀ {x y : G × ℕ} {m}, Path (Horoball t) x y m →
      Path (Edge t P d pcost) (cyclicEmbed x) (cyclicEmbed y) m from
    bridge (dyadic_horoball_walk t g j n)
  intro x y m h
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (cyclic_embed_edge ground e) ih


/-- Transfer the explicit dyadic walk to the metric on the whole cusped
graph, with the two conjugating word paths accounting for the constant. -/
theorem actual_cusped_upper (ground : ∀ g (i : ℤ), d g (g*t^i) ≤ i.natAbs)
    (dist : Node G I → Node G I → ℕ)
    (self : ∀ x, dist x x = 0)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (edge : ∀ {x y}, Edge t P d pcost x y → dist x y ≤ 1)
    (leftGround : ∀ a x y, dist (.base (a*x)) (.base (a*y)) = dist (.base x) (.base y))
    (g : G) (j : ℤ) : ∃ c : ℕ, ∀ n : ℕ,
    dist (.base 1) (.base (g*t^(j*(2:ℤ)^n)*g⁻¹)) ≤ 2*n+c := by
  refine ⟨dist (.base 1) (.base g)+dist (.base 1) (.base g⁻¹)+2*j.natAbs+1, ?_⟩
  intro n
  let a := g*t^(j*(2:ℤ)^n)
  have hb := FillingDescent.path_cost dist self triangle edge
    (actual_dyadic_path ground g j n)
  change dist (.base g) (.base a) ≤ _ at hb
  have hc : dist (.base a) (.base (a*g⁻¹)) = dist (.base 1) (.base g⁻¹) := by
    simpa only [mul_one] using leftGround a 1 g⁻¹
  change dist (.base 1) (.base (a*g⁻¹)) ≤ _
  calc dist (.base 1) (.base (a*g⁻¹)) ≤
      dist (.base 1) (.base g) + (dist (.base g) (.base a) + dist (.base a) (.base (a*g⁻¹))) :=
      (triangle _ _ _).trans (Nat.add_le_add_left (triangle _ _ _) _)
    _ ≤ _ := by rw [hc]; omega

/-- A primitive linear lower bound on the un-conjugated infinite cyclic
subgroup is enough. The surrounding g and g⁻¹ contribute a fixed constant. -/
theorem lower_after_conjugating (d : G → G → ℕ)
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (left : ∀ a x y, d (a*x) (a*y) = d x y)
    (undistorted : ∃ D E : ℕ, ∀ i : ℤ, i.natAbs ≤ D*d 1 (t^i)+E)
    (g : G) (j : ℤ) (hj : j ≠ 0) :
    ∃ D E : ℕ, ∀ n : ℕ, 2^n ≤ D*d 1 (g*t^(j*(2:ℤ)^n)*g⁻¹)+E := by
  obtain ⟨D,E,lower⟩ := undistorted
  let B := d 1 g⁻¹+d 1 g
  refine ⟨D,D*B+E,?_⟩
  intro n
  let i := j*(2:ℤ)^n
  let v := g*t^i*g⁻¹
  have e : g⁻¹*v*g = t^i := by dsimp [v]; group
  have left₁ : d g⁻¹ (g⁻¹*v) = d 1 v := by simpa only [mul_one] using left g⁻¹ 1 v
  have left₂ : d (g⁻¹*v) (g⁻¹*v*g) = d 1 g := by
    simpa only [mul_one] using left (g⁻¹*v) 1 g
  have ds : d 1 (t^i) ≤ d 1 v+B := by
    rw [← e]
    have ee := (triangle 1 g⁻¹ (g⁻¹*v*g)).trans
      (Nat.add_le_add_left (triangle g⁻¹ (g⁻¹*v) (g⁻¹*v*g)) _)
    rw [left₁,left₂] at ee
    dsimp [B]
    omega
  have hi : 2^n ≤ i.natAbs := by
    dsimp [i]
    rw [Int.natAbs_mul,Int.natAbs_pow]
    change 2^n ≤ j.natAbs * 2^n
    have hjp : 1 ≤ j.natAbs := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right (2^n) hjp
  calc 2^n ≤ i.natAbs := hi
    _ ≤ D*d 1 (t^i)+E := lower i
    _ ≤ D*(d 1 v+B)+E := Nat.add_le_add_right (Nat.mul_le_mul_left _ ds) _
    _ = D*d 1 v+(D*B+E) := by ring


end RecurrenceFormal.CuspedPath

#print axioms RecurrenceFormal.CuspedPath.project_annotated_path
#print axioms RecurrenceFormal.CuspedPath.actual_dyadic_path
#print axioms RecurrenceFormal.CuspedPath.actual_cusped_upper
#print axioms RecurrenceFormal.CuspedPath.lower_after_conjugating
