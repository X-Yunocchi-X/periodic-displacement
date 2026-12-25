import Presentation
import RelativeLink

/-! The relative triangle incidence before any CAT(0) theorem is used.
Collapsed vertices are the actual equivalence classes of left powers of T.
A germ retains its integer position on a line and its original edge direction. -/
namespace RecurrenceFormal.RelativeTriangle

open Presentation RelativeLink

def character (k : ℕ) : Gamma k →* Multiplicative ℤ :=
  representation k (Multiplicative.ofAdd 1) (Multiplicative.ofAdd (k + 1 : ℤ)) (by
    apply Multiplicative.toAdd.injective
    simp [two_nsmul, toAdd_mul]
    omega)

@[simp] theorem character_T (k : ℕ) : (character k (T k)).toAdd = 1 := by
  simp [character]

@[simp] theorem character_F (k : ℕ) : (character k (F k)).toAdd = (k : ℤ) + 1 := by
  simp [character]

def coord {k : ℕ} (g : Gamma k) (i : ℤ) : Gamma k := T k ^ i * g

theorem coord_add {k : ℕ} (g : Gamma k) (i j : ℤ) :
    coord (coord g i) j = coord g (j + i) := by simp [coord, zpow_add, mul_assoc]

theorem coord_injective {k : ℕ} (g : Gamma k) : Function.Injective (coord g) := by
  intro i j h
  have h' := congrArg (fun x => (character k x).toAdd) h
  simp [coord, toAdd_mul] at h'
  omega

def lineSetoid (k : ℕ) : Setoid (Gamma k) where
  r g h := ∃ i : ℤ, h = coord g i
  iseqv :=
    ⟨fun g => ⟨0, by simp [coord]⟩,
      by
        intro g h hgh
        obtain ⟨i, rfl⟩ := hgh
        exact ⟨-i, by simp [coord_add, coord]⟩,
      by
        intro g h j hgh hhj
        obtain ⟨i, rfl⟩ := hgh
        obtain ⟨n, rfl⟩ := hhj
        exact ⟨n+i, coord_add _ _ _⟩⟩

abbrev RelativeVertex (k : ℕ) := Quotient (lineSetoid k)
def vertex {k : ℕ} (g : Gamma k) : RelativeVertex k := Quotient.mk (lineSetoid k) g

theorem same_line_iff {k : ℕ} (g h : Gamma k) :
    vertex g = vertex h ↔ ∃ i : ℤ, h = coord g i := by
  change Quotient.mk (lineSetoid k) g = Quotient.mk (lineSetoid k) h ↔ (lineSetoid k).r g h
  exact ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

noncomputable def lineCoords {k : ℕ} (g : Gamma k) :
    ℤ ≃ {h : Gamma k // vertex h = vertex g} :=
  Equiv.ofBijective (fun i => ⟨coord g i, ((same_line_iff g (coord g i)).mpr ⟨i,rfl⟩).symm⟩)
    ⟨fun _ _ e => coord_injective g (congrArg Subtype.val e), by
      intro h
      obtain ⟨i, hi⟩ := (same_line_iff g h.val).mp h.property.symm
      exact ⟨i, Subtype.ext hi.symm⟩⟩

theorem closing_corner {k : ℕ} (g : Gamma k) :
    F k * (F k * g) = coord (F k * (T k * g)) (k : ℤ) := by
  rw [← mul_assoc, ← pow_two, relation]
  simp [coord, mul_assoc]

theorem positive_corner {k : ℕ} (g : Gamma k) :
    vertex g = vertex (T k * g) :=
  (same_line_iff g _).mpr ⟨1, by simp [coord]⟩

theorem negative_corner {k : ℕ} (g : Gamma k) :
    vertex (F k * (T k * g)) = vertex (F k * (F k * g)) :=
  (same_line_iff _ _).mpr ⟨k, closing_corner g⟩

/-- Each polygon is still indexed by the actual starting group element.
The entries are the three identified vertices of its relative triangle. -/
def triangle {k : ℕ} (g : Gamma k) : Fin 3 → RelativeVertex k :=
  ![vertex g, vertex (F k * g), vertex (F k * (T k * g))]

abbrev Germ (k : ℕ) := Side × Gamma k

/-- Three corner types of an actual translated relation polygon. -/
def forwardCorner {k : ℕ} (x y : Germ k) : Prop :=
  (∃ g : Gamma k, x = (.positive,g) ∧ y = (.positive,T k * g)) ∨
  (∃ g : Gamma k, x = (.negative,F k * (T k * g)) ∧ y = (.negative,F k * (F k * g))) ∨
  (∃ g : Gamma k, x = (.positive,F k * g) ∧ y = (.negative,F k * g))

def actualCorner {k : ℕ} (x y : Germ k) := forwardCorner x y ∨ forwardCorner y x

theorem forward_rails {k : ℕ} (x y : Germ k) : forwardCorner x y ↔
    (x.1 = .positive ∧ y.1 = .positive ∧ y.2 = coord x.2 1) ∨
    (x.1 = .negative ∧ y.1 = .negative ∧ y.2 = coord x.2 (k : ℤ)) ∨
    (x.1 = .positive ∧ y.1 = .negative ∧ y.2 = x.2) := by
  constructor
  · rintro (⟨g,rfl,rfl⟩ | ⟨g,rfl,rfl⟩ | ⟨g,rfl,rfl⟩)
    · exact Or.inl ⟨rfl,rfl,by simp [coord]⟩
    · exact Or.inr (Or.inl ⟨rfl,rfl,closing_corner g⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)
  · rcases x with ⟨a,x⟩
    rcases y with ⟨b,y⟩
    simp only [Prod.fst, Prod.snd]
    rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact Or.inl ⟨x,rfl,by simp [coord]⟩
    · let g := (T k)⁻¹ * ((F k)⁻¹ * x)
      have he : F k * (T k * g) = x := by simp [g]
      exact Or.inr (Or.inl ⟨g,by rw [he],by rw [closing_corner,he]⟩)
    · exact Or.inr (Or.inr ⟨(F k)⁻¹ * y,by simp,by simp⟩)

def gauge {k : ℕ} (g : Gamma k) (v : RelativeLink.Vertex) : Germ k :=
  (v.1,coord g v.2)

/-- The indexed link of the actual relative incidence is the graph whose
girth was proved in RelativeLink, with no geometric theorem as a premise. -/
theorem actual_link {k : ℕ} (hk : 0 < k) (g : Gamma k) (x y : RelativeLink.Vertex) :
    actualCorner (gauge g x) (gauge g y) ↔ (graph k hk).Adj x y := by
  have he (i j : ℤ) : coord g i = coord g j ↔ i = j := (coord_injective g).eq_iff
  rcases x with ⟨sx,i⟩
  rcases y with ⟨sy,j⟩
  cases sx <;> cases sy
  · rw [pos_adj]; simp [actualCorner,forward_rails,gauge,coord_add,he]; omega
  · rw [cross_adj]; simp [actualCorner,forward_rails,gauge,coord_add,he]; omega
  · rw [SimpleGraph.adj_comm, cross_adj]
    simp [actualCorner,forward_rails,gauge,coord_add,he,eq_comm]
  · rw [neg_adj]; simp [actualCorner,forward_rails,gauge,coord_add,he]; omega


abbrev GermsAt {k : ℕ} (g : Gamma k) :=
  Side × {h : Gamma k // vertex h = vertex g}

def rawGerm {k : ℕ} {g : Gamma k} (e : GermsAt g) : Germ k := (e.1,e.2.val)

noncomputable def gaugeEquiv {k : ℕ} (g : Gamma k) :
    RelativeLink.Vertex ≃ GermsAt g :=
  (Equiv.refl Side).prodCongr (lineCoords g)

theorem rawGauge {k : ℕ} (g : Gamma k) (x : RelativeLink.Vertex) :
    rawGerm (gaugeEquiv g x) = gauge g x := rfl

noncomputable def incidenceLink {k : ℕ} (hk : 0 < k) (g : Gamma k) :
    SimpleGraph (GermsAt g) where
  Adj e f := actualCorner (rawGerm e) (rawGerm f)
  symm := by
    intro a b hab
    exact hab.symm
  loopless := by
    intro a ha
    obtain ⟨x, rfl⟩ := (gaugeEquiv g).surjective a
    rw [rawGauge] at ha
    exact (graph k hk).loopless x ((actual_link hk g x x).mp ha)

noncomputable def incidenceIso {k : ℕ} (hk : 0 < k) (g : Gamma k) :
    (graph k hk).Iso (incidenceLink hk g) where
  toEquiv := gaugeEquiv g
  map_rel_iff' := by
    intro x y
    change actualCorner (rawGerm (gaugeEquiv g x)) (rawGerm (gaugeEquiv g y)) ↔ _
    rw [rawGauge, rawGauge, actual_link]

theorem incidence_egirth_ge_six {k : ℕ} (hk : 3 ≤ k) (g : Gamma k) :
    6 ≤ (incidenceLink (by omega) g).egirth := by
  let hpos : 0 < k := by omega
  let f := (incidenceIso hpos g).symm
  apply SimpleGraph.le_egirth.mpr
  intro a w hw
  have hw' := (SimpleGraph.Walk.map_isCycle_iff_of_injective (f := f.toHom) f.injective).mpr hw
  simpa only [SimpleGraph.Walk.length_map] using
    (SimpleGraph.le_egirth.mp (RelativeLink.egirth_ge_six hk)) _ _ hw'


end RecurrenceFormal.RelativeTriangle

#print axioms RecurrenceFormal.RelativeTriangle.lineCoords
#print axioms RecurrenceFormal.RelativeTriangle.actual_link
#print axioms RecurrenceFormal.RelativeTriangle.incidence_egirth_ge_six
