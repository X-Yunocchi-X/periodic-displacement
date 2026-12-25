import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Tactic

/-! The free basis substitution in the paper, with a two-sided inverse.
The target of the last forward letter is x_1*x_0⁻¹, not x_0⁻¹*x_1. -/
namespace RecurrenceFormal.Monodromy

abbrev Word (k : ℕ) := FreeGroup (Fin (k+1))

def x (k : ℕ) (i : Fin (k+1)) : Word k := FreeGroup.of i

def next (k : ℕ) (hk : 0 < k) (i : Fin (k+1)) : Word k :=
  if h : i.val < k then x k ⟨i.val+1, by omega⟩
  else x k ⟨1, by omega⟩ * (x k 0)⁻¹

def prev (k : ℕ) (i : Fin (k+1)) : Word k :=
  if h : i.val = 0 then (x k (Fin.last k))⁻¹ * x k 0
  else x k ⟨i.val-1, by omega⟩

def fwd (k : ℕ) (hk : 0 < k) : Word k →* Word k := FreeGroup.lift (next k hk)
def rev (k : ℕ) : Word k →* Word k := FreeGroup.lift (prev k)

@[simp] theorem fwd_x (k : ℕ) (hk : 0 < k) (i : Fin (k+1)) :
    fwd k hk (x k i) = next k hk i := FreeGroup.lift.of
@[simp] theorem rev_x (k : ℕ) (i : Fin (k+1)) :
    rev k (x k i) = prev k i := FreeGroup.lift.of

theorem rev_fwd (k : ℕ) (hk : 0 < k) :
    (rev k).comp (fwd k hk) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  change rev k (fwd k hk (x k i)) = x k i
  rw [fwd_x]
  unfold next
  split
  · rename_i hi
    have hne : i.val + 1 ≠ 0 := by omega
    rw [rev_x]
    simp only [prev, Fin.val_mk, dif_neg hne]
    congr
  · rename_i hi
    have e : i = Fin.last k := Fin.ext (by simp; omega)
    rw [map_mul, map_inv, rev_x, rev_x]
    have h₁ : prev k ⟨1, by omega⟩ = x k 0 := by simp [prev]
    have h₀ : prev k 0 = (x k (Fin.last k))⁻¹ * x k 0 := by simp [prev]
    rw [h₁, h₀, e]
    group

theorem fwd_rev (k : ℕ) (hk : 0 < k) :
    (fwd k hk).comp (rev k) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro i
  change fwd k hk (rev k (x k i)) = x k i
  rw [rev_x]
  unfold prev
  split
  · rename_i hi
    have e : i = 0 := Fin.ext hi
    have hlast : next k hk (Fin.last k) = x k ⟨1, by omega⟩ * (x k 0)⁻¹ := by
      simp [next]
    have hzero : next k hk 0 = x k ⟨1, by omega⟩ := by simp [next,hk]
    rw [map_mul,map_inv,fwd_x,fwd_x,hlast,hzero,e]
    group
  · rename_i hi
    have hlt : i.val - 1 < k := by omega
    rw [fwd_x]
    simp only [next, Fin.val_mk,dif_pos hlt]
    congr
    omega

def basisAutomorphism (k : ℕ) (hk : 0 < k) : Word k ≃* Word k :=
  { fwd k hk with
    invFun := rev k
    left_inv := fun x => DFunLike.congr_fun (rev_fwd k hk) x
    right_inv := fun x => DFunLike.congr_fun (fwd_rev k hk) x }

end RecurrenceFormal.Monodromy

#print axioms RecurrenceFormal.Monodromy.basisAutomorphism
