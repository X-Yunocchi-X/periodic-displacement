import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic

/-! Algebraic development of a relative chart: preserve indexed integer
positions and lift exact old-group voltage words through a voltage subgroup.
The entrance membership and link audits of the particular finite chart
are separate; this module supplies their reusable algebraic target. -/
namespace RecurrenceFormal.RelativeCoreVoltage

variable {G V E : Type*} [Group G]

def word (t f : G) (u v : G) (i j : ℤ) : G := u*t^i*f*(t^j)⁻¹*v⁻¹

/-- Right cosets Lg are represented through inversion in Mathlib's genuine
left quotient. Voltage membership is exactly equality of old chart slots. -/
theorem word_mem_iff (L : Subgroup G) (t f u v : G) (i j : ℤ) :
    word t f u v i j ∈ L ↔
      (QuotientGroup.mk (u*t^i*f)⁻¹ : G ⧸ L) = QuotientGroup.mk (v*t^j)⁻¹ := by
  rw [QuotientGroup.eq]
  simp only [word,inv_inv,mul_inv_rev,mul_assoc]

structure Chart (L : Subgroup G) (t f : G) (V E : Type*) where
  representative : V → G
  src : E → V
  dst : E → V
  srcIndex : E → ℤ
  dstIndex : E → ℤ
  slot : ∀ e,
    (QuotientGroup.mk ((representative (src e))*t^(srcIndex e)*f)⁻¹ : G ⧸ L) =
      QuotientGroup.mk ((representative (dst e))*t^(dstIndex e))⁻¹

variable {L : Subgroup G} {t f : G}

def voltage (C : Chart L t f V E) (e : E) : L :=
  ⟨word t f (C.representative (C.src e)) (C.representative (C.dst e))
    (C.srcIndex e) (C.dstIndex e), (word_mem_iff _ _ _ _ _ _ _).mpr (C.slot e)⟩

def upperEdge (C : Chart L t f V E) (g : L) (e : E) : L × V :=
  (g*voltage C e, C.dst e)

def physical (C : Chart L t f V E) (g : L) (v : V) (i : ℤ) : G :=
  (g : G) * C.representative v * t^i

theorem physical_edge (C : Chart L t f V E) (g : L) (e : E) :
    physical C (upperEdge C g e).1 (C.dst e) (C.dstIndex e) =
      physical C g (C.src e) (C.srcIndex e)*f := by
  simp only [physical,upperEdge,voltage,Subgroup.coe_mul,word]
  group

def imageVertex (C : Chart L t f V E) (g : L) (v : V) : G ⧸ Subgroup.zpowers t :=
  QuotientGroup.mk ((g : G) * C.representative v)

theorem physical_maps_to_vertex (C : Chart L t f V E) (g : L) (v : V) (i : ℤ) :
    (QuotientGroup.mk (physical C g v i) : G ⧸ Subgroup.zpowers t) = imageVertex C g v := by
  rw [imageVertex, QuotientGroup.eq]
  have he : (physical C g v i)⁻¹ * ((g : G)*C.representative v) = t^(-i) := by
    rw [physical,zpow_neg]
    group
  rw [he]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers t) _

theorem triangle_voltage {G : Type*} [Group G] (t f : G) (k i j h : ℤ) (u v w : G)
    (hrel : f * f = t * f * t ^ k) :
    word t f u v i j * word t f v w j (h+k) = word t f u w (i+1) h := by
  unfold word
  calc
    _ = u * t^i * (f*f) * (t^(h+k))⁻¹ * w⁻¹ := by group
    _ = _ := by
      rw [hrel, zpow_add t h k, zpow_add t i 1, zpow_one, mul_inv_rev]
      group

/-- Oriented edge walks track exact products. An inverse arrow carries the
inverse label; no assertion about geodesics is built into these walks. -/
inductive VoltageWalk (C : Chart L t f V E) : V → V → L → Prop where
  | empty (v : V) : VoltageWalk C v v 1
  | forward (e : E) : VoltageWalk C (C.src e) (C.dst e) (voltage C e)
  | backward (e : E) : VoltageWalk C (C.dst e) (C.src e) (voltage C e)⁻¹
  | concat {u v w : V} {a b : L} :
      VoltageWalk C u v a → VoltageWalk C v w b → VoltageWalk C u w (a*b)

theorem reverse_walk (C : Chart L t f V E) {u v : V} {a : L} (p : VoltageWalk C u v a) :
    VoltageWalk C v u a⁻¹ := by
  induction p with
  | empty v => simpa only [inv_one] using (VoltageWalk.empty v : VoltageWalk C v v 1)
  | forward e => exact .backward e
  | backward e => simpa only [inv_inv] using (VoltageWalk.forward e : VoltageWalk C _ _ _)
  | concat _ _ h q => simpa only [mul_inv_rev] using q.concat h

def rootVoltages (C : Chart L t f V E) (o : V) : Subgroup L where
  carrier := {a | VoltageWalk C o o a}
  one_mem' := .empty o
  mul_mem' := VoltageWalk.concat
  inv_mem' := reverse_walk C

/-- If the seed loops generate L as a subgroup, they connect the whole
fiber above the marked root. Connectivity of the template then connects
the full developed graph. -/
theorem every_lift_reachable (C : Chart L t f V E) (o : V) (S : Set L)
    (seed : ∀ s ∈ S, VoltageWalk C o o s) (gen : Subgroup.closure S = ⊤)
    (connected : ∀ v, ∃ b : L, VoltageWalk C o v b) (g : L) (v : V) :
    VoltageWalk C o v g := by
  have le : Subgroup.closure S ≤ rootVoltages C o := (Subgroup.closure_le (rootVoltages C o)).mpr seed
  rw [gen] at le
  obtain ⟨b,hb⟩ := connected v
  have ha : VoltageWalk C o o (g*b⁻¹) := le (show g*b⁻¹ ∈ (⊤ : Subgroup L) from trivial)
  simpa only [inv_mul_cancel_right] using ha.concat hb

theorem singular_disk_face_bound
    (faces edges inner outer perimeter : ℕ)
    (hEuler : inner + outer + faces = edges + 1)
    (hInc : 2 * edges = 3 * faces + perimeter)
    (hOuter : outer ≤ perimeter)
    (hAngles : 42 * inner ≤ 20 * faces) : faces + 42 ≤ 21 * perimeter := by omega

theorem short_disk_corner_budget
    (faces edges inner outer perimeter externalCorners : ℕ)
    (hEuler : inner + outer + faces = edges + 1)
    (hInc : 2 * edges = 3 * faces + perimeter)
    (hOuter : outer ≤ perimeter)
    (hCorners : 6 * inner + externalCorners ≤ 3 * faces) :
    externalCorners + 6 ≤ 3 * perimeter := by omega

end RecurrenceFormal.RelativeCoreVoltage

#print axioms RecurrenceFormal.RelativeCoreVoltage.physical_edge
#print axioms RecurrenceFormal.RelativeCoreVoltage.triangle_voltage
#print axioms RecurrenceFormal.RelativeCoreVoltage.every_lift_reachable
#print axioms RecurrenceFormal.RelativeCoreVoltage.singular_disk_face_bound
