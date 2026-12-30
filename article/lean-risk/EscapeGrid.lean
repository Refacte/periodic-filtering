import EscapeBudget
import Mathlib.Data.Nat.Sqrt
namespace Periodic.EscapeGrid
noncomputable section
open Periodic.EscapeOrbit Periodic.EscapeRound Periodic.EscapeBudget
set_option maxHeartbeats 1000000
variable {X : ℤ} {s k V M P R j : ℕ}

/-- Python uses isqrt(V*M-1)+1 for the upward square root. -/
def radius (X : ℤ) (V M : ℕ) := max X.natAbs ((V*M-1).sqrt+1)

def span (s k R M : ℕ) := min s (M/(4*2^k*R))

theorem radius_pos (X : ℤ) (V M : ℕ) : 0 < radius X V M :=
  lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)

theorem sqrt_bounds (n : ℕ) (hn : 0 < n) :
    ((n-1).sqrt+1-1)^2 < n ∧ n ≤ ((n-1).sqrt+1)^2 := by
  rw [Nat.add_sub_cancel]
  have h := Nat.sqrt_le (n-1)
  rw [← sq] at h
  have h' : n-1 < ((n-1).sqrt+1)^2 := Nat.lt_succ_sqrt' (n-1)
  omega

theorem radius_sq (X : ℤ) (V M : ℕ) : V*M ≤ (radius X V M)^2 := by
  by_cases h : 0 < V*M
  · exact (sqrt_bounds _ h).2.trans (Nat.pow_le_pow_left (le_max_right _ _) _)
  · omega

theorem x_bound (X : ℤ) (V M : ℕ) :
    |(X:ℝ)/M| ≤ radius X V M * (1/(M:ℝ)) := by
  rw [abs_div, ← Int.cast_abs, ← Nat.cast_natAbs, abs_of_nonneg (show (0:ℝ) ≤ M by positivity),
    ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) (by positivity)

theorem v_bound (X : ℤ) (V : ℕ) (hM : 0 < M) :
    (V:ℝ)/M ≤ (radius X V M * (1/(M:ℝ)))^2 := by
  have h : (V:ℝ)*M ≤ (radius X V M:ℝ)^2 := by exact_mod_cast radius_sq X V M
  field_simp
  linarith

theorem span_le (s k R M : ℕ) : span s k R M * (4*2^k*R) ≤ M :=
  le_trans (Nat.mul_le_mul_right _ (min_le_right _ _)) (Nat.div_mul_le_self _ _)

theorem span_bound (s k R : ℕ) (hM : 0 < M) :
    4*(2:ℝ)^k*(R*(1/(M:ℝ)))*(span s k R M) ≤ 1 := by
  have h : (span s k R M:ℝ) * (4*2^k*R) ≤ (M:ℝ) := by
    exact_mod_cast span_le s k R M
  field_simp
  linarith

/-- Real jump coordinates expressed directly in terms of the input integers. -/
def result (X : ℤ) (V M s k : ℕ) :=
  jump (1/M) (V/M) (X/M) (span s k (radius X V M) M) (depth (radius X V M) k)

theorem block (X : ℤ) (V s : ℕ) (hk : 0 < k) (hM : 0 < M) :
    (f (V/M))^[span s k (radius X V M) M] ((X:ℝ)/M+1)-3*(1/M) ≤ result X V M s k ∧
    result X V M s k ≤ (f (V/M))^[span s k (radius X V M) M] ((X:ℝ)/M+1) := by
  exact Periodic.EscapeRound.block (by positivity) (by positivity)
    (v_bound X V hM) (x_bound X V M) hk (span_bound _ _ _ hM)

theorem small_radius (h : 0 < span s k R M) (hR : 0 < R) : R < M := by
  have hn : 1 ≤ 2^k := Nat.one_le_two_pow
  have hb : 1*4*R ≤ span s k R M * (4*2^k*R) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul h (Nat.mul_le_mul_right _ (by omega))
  have hu := hb.trans (span_le s k R M)
  omega

theorem rows (h : 0 < span s k (radius X V (2^P)) (2^P)) (hk : 0 < k)
    (hj : j ≤ depth (radius X V (2^P)) k) :
    |(2:ℝ)^P * (2*2^P)^(depth (radius X V (2^P)) k) *
    Periodic.EscapeMajor.cut (Periodic.EscapeMajor.orbit ((V:ℝ)/2^P) ((X:ℝ)/2^P) j)
      (depth (radius X V (2^P)) k)| ≤ 2^(2*P^2+5*P+1) := by
  have hr := small_radius h (radius_pos _ _ _)
  have hx := x_bound X V (2^P)
  have hv := v_bound X V (by positivity : 0 < (2:ℕ)^P)
  push_cast at hx hv
  have hb : (radius X V (2^P) : ℝ) * (1/2^P) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : (0:ℝ) < 2^P), one_mul]
    exact_mod_cast hr.le
  apply storage (hx.trans hb) (by positivity) _ hj (depth_le hk hr)
  simpa using hv.trans (pow_le_pow_left₀ (by positivity) hb 2)

#print axioms radius_pos
#print axioms sqrt_bounds
#print axioms radius_sq
#print axioms x_bound
#print axioms v_bound
#print axioms span_le
#print axioms span_bound
#print axioms block
#print axioms small_radius
#print axioms rows
end
end Periodic.EscapeGrid
