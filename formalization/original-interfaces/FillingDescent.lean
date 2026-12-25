import CuspProjection
import SelectiveHeight

/-! Connect the dyadic comparison in an actual cyclic chamber to the relative
and ordinary subgroup height witnesses. The geometry of a sufficiently long
H-wide filling must still produce the stated shallow paths and quotients. -/
namespace RecurrenceFormal.FillingDescent

open CuspProjection SelectiveHeight
variable {G : Type*} [Group G]

theorem path_cost {W : Type*} {R : W → W → Prop}
    (d : W → W → ℕ) (self : ∀ x, d x x = 0)
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (edge : ∀ {x y}, R x y → d x y ≤ 1)
    {x y : W} {n : ℕ} (p : Path R x y n) : d x y ≤ n := by
  induction p with
  | nil x => simp [self]
  | @cons x y z n h _ ih =>
    exact (triangle x y z).trans (by have he := edge h; omega)

/-- The fixed conjugating paths cost a constant. A concrete path of
length 2n+2|j|+1 runs from g to g*T^(j*2^n) in the A horoball. -/
theorem cusped_upper {W : Type*} (t : G)
    (d : W → W → ℕ) (ground : G → W)
    (self : ∀ x, d x x = 0)
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (leftGround : ∀ a x y, d (ground (a*x)) (ground (a*y)) = d (ground x) (ground y))
    (chamber : G → G × ℕ → W)
    (depthZero : ∀ g x, chamber g (x,0) = ground (g*x))
    (edge : ∀ g {x y}, Horoball t x y → d (chamber g x) (chamber g y) ≤ 1)
    (g : G) (j : ℤ) :
    ∃ c : ℕ, ∀ n : ℕ, d (ground 1) (ground (g*t^(j*(2:ℤ)^n)*g⁻¹)) ≤ 2*n+c := by
  refine ⟨d (ground 1) (ground g)+d (ground 1) (ground g⁻¹)+2*j.natAbs+1, ?_⟩
  intro n
  let a : G := g*t^(j*(2:ℤ)^n)
  have hb := path_cost (fun x y => d (chamber g x) (chamber g y))
    (fun x => self _) (fun x y z => triangle _ _ _) (edge g)
    (dyadic_horoball_walk t 1 j n)
  simp only [depthZero, mul_one, one_mul] at hb
  change d (ground g) (ground a) ≤ _ at hb
  have hc : d (ground a) (ground (a*g⁻¹)) = d (ground 1) (ground g⁻¹) := by
    simpa only [mul_one] using leftGround a 1 g⁻¹
  change d (ground 1) (ground (a*g⁻¹)) ≤ _
  calc d (ground 1) (ground (a*g⁻¹)) ≤
      d (ground 1) (ground g) + (d (ground g) (ground a) + d (ground a) (ground (a*g⁻¹))) :=
      (triangle _ _ _).trans (Nat.add_le_add_left (triangle _ _ _) _)
    _ ≤ _ := by rw [hc]; omega

/-- Finite peripherals are harmless; for the single retained cyclic one
we use the proof excluding nonzero conjugated powers. -/
theorem avoids_family_of_cyclic (H : Subgroup G) (family : Set (Subgroup G))
    (t : G)
    (kinds : ∀ P ∈ family, P = Subgroup.zpowers t ∨ (P : Set G).Finite)
    (noPower : ∀ g : G, ∀ j : ℤ, j ≠ 0 → g*t^j*g⁻¹ ∉ H) :
    AvoidsInfinite H family := by
  intro P hP g
  rcases kinds P hP with hP' | hf
  · subst P
    apply (Set.finite_singleton (1 : G)).subset
    intro x hx
    obtain ⟨j,hj⟩ := (Subgroup.mem_zpowers_iff.mp hx.2)
    have eqx : x = g*t^j*g⁻¹ := by
      rw [hj]
      group
    by_cases hz : j = 0
    · simp [eqx,hz]
    · exact False.elim (noPower g j hz (eqx ▸ hx.1))
  · let f : G → G := fun x => g⁻¹*x*g
    have fi : Function.Injective f := by
      intro a b eq
      exact mul_left_cancel (mul_right_cancel eq)
    apply (hf.preimage fi.injOn).subset
    exact fun _ h => h.2

/-- The exact use of a published malnormal core: it covers any infinite
intersection that is minimal among infinite intersections, not a preproved
new strict height drop for the designated-peripheral filling. -/
theorem maximum_captured {H : Subgroup G} {periph : Set (Subgroup G)} {n : ℕ}
    (hmax : ¬ OrdinaryWitness H (n+1))
    (coreCover : ∀ (p : Placement H n), (meet p).Infinite →
      (∀ (m : ℕ) (q : Placement H m), (meet q).Infinite →
        meet q ⊆ meet p → meet p = meet q) →
      ∃ P ∈ periph, ∃ g : G, meet p ⊆ inConj P g) :
    ∀ p : Placement H n, (meet p).Infinite →
      ∃ P ∈ periph, ∃ g : G, meet p ⊆ inConj P g := by
  intro p hp
  exact coreCover p hp (fun _ q hq hsub => maximal_meet_is_minimal p q hmax hq hsub)

variable {K : Type*} [Group K]

/-- Combined post-filling proof with actual subgroup witnesses. The upper
path, lower growth and exclusion are not encoded as a result on height.
The mildly abstract metric inputs come from the separately checked
cusped-space facts at the intended application. -/
theorem height_drops_after_shallow_filling
    (H : Subgroup G) (J : Subgroup K) (oldFamily : Set (Subgroup G))
    (newFamily : Set (Subgroup K)) (finiteFamily : Set (Subgroup K))
    (t : K) (n M B D : ℕ) (hn : 0<n)
    (hmax : ¬ OrdinaryWitness H (n+1))
    (coreCover : ∀ (p : Placement H n), (meet p).Infinite →
      (∀ (m : ℕ) (q : Placement H m), (meet q).Infinite →
        meet q ⊆ meet p → meet p = meet q) →
      ∃ P ∈ oldFamily, ∃ g : G, meet p ⊆ inConj P g)
    (mono : RelativeWitness J newFamily n → RelativeWitness H oldFamily n)
    (kinds : ∀ P ∈ newFamily, P = Subgroup.zpowers t ∨ (P : Set K).Finite)
    (dist cusp : K → K → ℕ)
    (self : ∀ x, dist x x = 0)
    (triangle : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (cyclic : ∀ g (i : ℤ), dist g (g*t^i) ≤ B*i.natAbs)
    (finiteDiam : ∀ P ∈ finiteFamily, ∀ g h, g⁻¹*h ∈ P → dist g h ≤ D)
    (shallow : ∀ h ∈ J, Pieces t finiteFamily dist M 1 h (cusp 1 h))
    (upper : ∀ g : K, ∀ j : ℤ, ∃ c : ℕ,
      ∀ m : ℕ, cusp 1 (g*t^(j*(2:ℤ)^m)*g⁻¹) ≤ 2*m+c)
    (lower : ∀ g : K, ∀ j : ℤ, j ≠ 0 → ∃ d e : ℕ,
      ∀ m : ℕ, 2^m ≤ d*dist 1 (g*t^(j*(2:ℤ)^m)*g⁻¹)+e) :
    ¬ OrdinaryWitness J n := by
  apply strict_drop_from_selective_step hn (maximum_captured hmax coreCover) mono
  exact avoids_family_of_cyclic J newFamily t kinds
    (excludes_accidental_power t J dist cusp finiteFamily M B D self triangle cyclic
      finiteDiam shallow upper lower)

end RecurrenceFormal.FillingDescent

#print axioms RecurrenceFormal.FillingDescent.cusped_upper
#print axioms RecurrenceFormal.FillingDescent.avoids_family_of_cyclic
#print axioms RecurrenceFormal.FillingDescent.height_drops_after_shallow_filling
