import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Filter134.Shortcut
noncomputable section
open Finset
set_option maxHeartbeats 1000000

def pair (x : ℝ) (i : ℕ) : ℝ := x^2-(2*(i:ℝ)+1)^2
def pencil (x : ℝ) := ∏ i ∈ range 6, pair x i

theorem pair_bounds {x : ℝ} (hx : 262 ≤ x) {i : ℕ} (hi : i ∈ range 6) :
    0 < pair x i ∧ 1 ≤ (2*(i:ℝ)+1)^2 ∧ (2*(i:ℝ)+1)^2 ≤ 121 := by
  have hj : (i:ℝ) ≤ 5 := by
    have h := mem_range.mp hi
    exact_mod_cast (show i ≤ 5 by omega)
  have h0 : 0 ≤ (i:ℝ) := by positivity
  have h1 : 1 ≤ (2*(i:ℝ)+1)^2 := by nlinarith
  have h2 : (2*(i:ℝ)+1)^2 ≤ 121 := by nlinarith
  exact ⟨by unfold pair; nlinarith,h1,h2⟩

theorem pencil_pos {x : ℝ} (hx : 262 ≤ x) : 0 < pencil x :=
  prod_pos (fun _ h => (pair_bounds hx h).1)

theorem rise {x y : ℝ} (hx : 262 ≤ x) (hy : 2*x ≤ y) :
    4096*pencil x < pencil y := by
  unfold pencil
  rw [show (4096:ℝ) = ∏ _i ∈ range 6, (4:ℝ) by norm_num,← prod_mul_distrib]
  apply prod_lt_prod_of_nonempty
  · intro i hi
    exact mul_pos (by norm_num) (pair_bounds hx hi).1
  · intro i hi
    have h := (pair_bounds hx hi).2.1
    unfold pair
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+2*x by linarith)]
  · exact ⟨0,by simp⟩

theorem fall {x y : ℝ} (hx : 262 ≤ x) (hy : 262 ≤ y) (h : y ≤ 2*x-1) :
    pencil y < 4096*pencil x := by
  unfold pencil
  rw [show (4096:ℝ) = ∏ _i ∈ range 6, (4:ℝ) by norm_num,← prod_mul_distrib]
  apply prod_lt_prod_of_nonempty
  · intro i hi
    exact (pair_bounds hy hi).1
  · intro i hi
    have h1 := (pair_bounds hx hi).2.2
    unfold pair
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2*x-1+y by linarith)]
  · exact ⟨0,by simp⟩

theorem step (x : ℝ) :
    pencil (x+2) * (x-11) = pencil x * (x+13) := by
  simp only [pencil,prod_range_succ,prod_range_zero,pair]
  push_cast
  ring

def ratio (j i : ℕ) := ((j:ℝ)+2*i-21)/((j:ℝ)+2*i+3)

theorem cancel {j : ℕ} (hj : 272 ≤ j) (n : ℕ) :
    (∏ i ∈ range n, ratio j i) * pencil ((j:ℝ)+2*n-10) = pencil ((j:ℝ)-10) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ,mul_assoc]
    suffices h : ratio j n * pencil ((j:ℝ)+2*(↑(n+1:ℕ):ℝ)-10) =
        pencil ((j:ℝ)+2*n-10) by rwa [h]
    have hj' : (272:ℝ) ≤ j := by exact_mod_cast hj
    have h := step ((j:ℝ)+2*n-10)
    unfold ratio
    push_cast
    rw [show (j:ℝ)+2*((n:ℝ)+1)-10 = (j:ℝ)+2*n-10+2 by ring]
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity)]
    linarith only [h]

-- For n consecutive steps j,j+2,...,j+2n-2, the final integer test
-- is exactly j ≤ 2n+10, including the empty product.
theorem exact_product {j : ℕ} (hj : 272 ≤ j) (n : ℕ) :
    (∏ i ∈ range n, ratio j i) ≤ 1/4096 ↔ j ≤ 2*n+10 := by
  have hj' : (272:ℝ) ≤ j := by exact_mod_cast hj
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hx : 262 ≤ (j:ℝ)-10 := by linarith
  have hy : 262 ≤ (j:ℝ)+2*n-10 := by linarith
  have hp := pencil_pos hy
  rw [← mul_le_mul_iff_left₀ hp,cancel hj n]
  constructor
  · intro hb
    by_contra! hn'
    have ho : (2:ℝ)*n+11 ≤ j := by
      exact_mod_cast (show 2*n+11 ≤ j by omega)
    have h := fall hx hy (by linarith)
    linarith
  · intro hu
    have ho : (j:ℝ) ≤ 2*n+10 := by exact_mod_cast hu
    have h := rise (y:=(j:ℝ)+2*n-10) hx (by linarith)
    linarith

theorem end_test {j k : ℕ} (hj : 272 ≤ j) (hk : j ≤ k) (ha : j%2 = k%2) :
    (∏ i ∈ range ((k-j)/2+1), ratio j i) ≤ 1/4096 ↔ 2*j ≤ k+12 := by
  rw [exact_product hj]
  omega

#print axioms pair_bounds
#print axioms pencil_pos
#print axioms rise
#print axioms fall
#print axioms step
#print axioms cancel
#print axioms exact_product
#print axioms end_test
end
end Filter134.Shortcut
