import EscapeTail
import Mathlib.Data.Nat.Size
namespace Periodic.EscapeRound
noncomputable section
open Polynomial Periodic.EscapeMajor Periodic.EscapeTail Periodic.EscapeOrbit
set_option maxHeartbeats 1000000
variable {x v δ a : ℝ} {j k R i : ℕ}

/-- Number of retained powers above the constant term. -/
def depth (R k : ℕ) := (R.size + k - 1) / k

def floorGrid (δ x : ℝ) : ℝ := δ * ⌊x / δ⌋

def jump (δ v x : ℝ) (j m : ℕ) : ℝ :=
  1 + floorGrid δ (cut (orbit v x j) m) - δ

theorem depth_bound (R : ℕ) (hk : 0 < k) : R.size ≤ k * depth R k := by
  unfold depth
  have e := Nat.div_add_mod (R.size + k - 1) k
  have h := Nat.mod_lt (R.size + k - 1) hk
  omega

theorem radix (R : ℕ) (hk : 0 < k) :
    2*(R:ℝ) ≤ ((2:ℝ)^k)^(depth R k+1) := by
  have hn : R < 2^(k*depth R k) := Nat.size_le.mp (depth_bound R hk)
  have hr : (R:ℝ) ≤ 2^(k*depth R k) := by exact_mod_cast hn.le
  have ht : (2:ℝ) ≤ 2^k := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ k from hk)
  rw [pow_succ, mul_comm, ← pow_mul]
  exact mul_le_mul hr ht (by norm_num) (by positivity)

theorem grid_tail (hδ : 0 < δ) (hv : 0 ≤ v) (hv' : v ≤ (R*δ)^2) (hx : |x| ≤ R*δ)
    (hk : 0 < k) (h : 4*2^k*(R*δ)*j ≤ 1) :
    |(orbit v x j).eval 1 - cut (orbit v x j) (depth R k)| ≤ δ := by
  have ht : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  apply le_trans (tail hv hv' hx ht h _)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (2^k)^(depth R k+1))]
  linarith only [mul_le_mul_of_nonneg_right (radix R hk) hδ.le]

theorem floor_bounds (hδ : 0 < δ) (a : ℝ) :
    a - δ < floorGrid δ a ∧ floorGrid δ a ≤ a := by
  unfold floorGrid
  constructor
  · linarith [(div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (a/δ))]
  · rw [mul_comm]
    exact (le_div_iff₀ hδ).mp (Int.floor_le (a/δ))

theorem guard (hδ : 0 < δ) (h : |x-a| ≤ δ) :
    x+1-3*δ ≤ 1+floorGrid δ a-δ ∧ 1+floorGrid δ a-δ ≤ x+1 := by
  obtain ⟨u,w⟩ := floor_bounds hδ a
  obtain ⟨b,c⟩ := abs_le.mp h
  constructor <;> linarith

/-- (9) and downward rounding imply the block guarantee (6) for the shifted iterate. -/
theorem block (hδ : 0 < δ) (hv : 0 ≤ v) (hv' : v ≤ (R*δ)^2) (hx : |x| ≤ R*δ)
    (hk : 0 < k) (h : 4*2^k*(R*δ)*j ≤ 1) :
    (f v)^[j] (x+1)-3*δ ≤ jump δ v x j (depth R k) ∧
    jump δ v x j (depth R k) ≤ (f v)^[j] (x+1) := by
  rw [← translate]
  exact guard hδ (grid_tail hδ hv hv' hx hk h)

/-- One positive-length jump carries the parameter sandwich at index i to the
same sandwich at index i+j+1. -/
theorem shadow (hδ : 0 < δ) (hv : 6*δ ≤ v) (hv' : v ≤ (R*δ)^2) (hx : |x| ≤ R*δ)
    (hk : 0 < k) (h : 4*2^k*(R*δ)*(↑(j+1 : ℕ)) ≤ 1)
    (ha : yval (v-6*δ) i ≤ x+1) (hb : x+1 ≤ yval v i) :
    yval (v-6*δ) (i+j+1) ≤ jump δ v x (j+1) (depth R k) ∧
    jump δ v x (j+1) (depth R k) ≤ yval v (i+j+1) := by
  obtain ⟨a,b⟩ := block hδ (by linarith : 0 ≤ v) hv' hx hk h
  exact Periodic.EscapeShadow.block hv hδ.le ha hb a b

#print axioms depth_bound
#print axioms radix
#print axioms grid_tail
#print axioms floor_bounds
#print axioms guard
#print axioms block
#print axioms shadow
end
end Periodic.EscapeRound
