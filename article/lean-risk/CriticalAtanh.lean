import CriticalEndpoints
namespace Periodic.CriticalAtanh
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {x y : ℝ}

def ratio (y : ℝ) : ℝ := (y-1)/(y+1)

def summand (x : ℝ) (j : ℕ) : ℝ := x^(2*j+1) / (2*j+1:ℝ)

def sum (x : ℝ) (P : ℕ) : ℝ := 2 * ∑ j ∈ range P, summand x j

def units (y : ℝ) (P : ℕ) : ℤ :=
  ∑ j ∈ range P, ⌊2*summand (ratio y) j * 2^P⌋

def approx (y : ℝ) (P : ℕ) : ℝ := (units y P : ℝ) / 2^P

theorem parameter (hl : 1 ≤ y) (hu : y ≤ 2) :
    0 ≤ ratio y ∧ ratio y ≤ 1/3 ∧ (1+ratio y)/(1-ratio y) = y := by
  have hp : 0 < y+1 := by linarith
  have h : ratio y ≤ 1/3 := (div_le_iff₀ hp).mpr (by linarith)
  refine ⟨div_nonneg (by linarith) hp.le, h, ?_⟩
  rw [div_eq_iff (by linarith : 1-ratio y ≠ 0)]
  unfold ratio
  field_simp
  ring

theorem remainder (hl : 0 ≤ x) (hu : x ≤ 1/3) (P : ℕ) :
    2*(x^(2*P+1)/(1-x^2)) ≤ 1/(2:ℝ)^P := by
  have h1 : 2*x ≤ 1-x^2 := by nlinarith
  have h2 : x^2 ≤ 1/2 := by nlinarith
  have hd : 0 < 1-x^2 := by linarith
  have h3 := pow_le_pow_left₀ (sq_nonneg x) h2 P
  rw [one_div, inv_pow] at h3
  rw [pow_succ, pow_mul, ← mul_div_assoc, div_le_iff₀ hd, one_div]
  linarith only [mul_le_mul h3 h1 (by positivity) (by positivity)]

theorem exact_series (hl : 1 ≤ y) (hu : y ≤ 2) (P : ℕ) :
    sum (ratio y) P ≤ Real.log y ∧ Real.log y ≤ sum (ratio y) P + 1/2^P := by
  obtain ⟨h1,h2,h3⟩ := parameter hl hu
  have h4 : ratio y < 1 := by linarith
  have lower := Real.sum_range_le_log_div h1 h4 P
  have upper := Real.log_div_le_sum_range_add h1 h4 P
  rw [h3] at lower upper
  unfold sum summand
  constructor <;> linarith only [lower, upper, remainder h1 h2 P]

theorem floors (y : ℝ) (P : ℕ) :
    approx y P ≤ sum (ratio y) P ∧
    sum (ratio y) P ≤ approx y P + P*(1/2^P) := by
  let v := fun j => 2*summand (ratio y) j * 2^P
  have hi : (units y P:ℝ) ≤ ∑ j ∈ range P, v j := by
    unfold units
    push_cast
    exact sum_le_sum (fun j _ => Int.floor_le (v j))
  have lo : (∑ j ∈ range P, v j) ≤ (units y P:ℝ) + P := by
    unfold units
    push_cast
    have h := sum_le_sum (s := range P) (fun j _ => (Int.lt_floor_add_one (v j)).le)
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one] at h
    exact h
  have he : (∑ j ∈ range P, v j) = sum (ratio y) P * 2^P := by
    unfold sum v
    rw [← sum_mul, ← mul_sum]
  rw [he] at hi lo
  unfold approx
  constructor
  · exact (div_le_iff₀ (by positivity)).mpr hi
  · rw [← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)]
    simpa using lo

theorem log_error (hl : 1 ≤ y) (hu : y ≤ 2) (P : ℕ) :
    |approx y P - Real.log y| ≤ ((P:ℝ)+1)*(1/2^P) := by
  obtain ⟨a,b⟩ := exact_series hl hu P
  obtain ⟨c,d⟩ := floors y P
  rw [abs_of_nonpos (sub_nonpos.mpr (c.trans a))]
  linarith

#print axioms parameter
#print axioms remainder
#print axioms exact_series
#print axioms floors
#print axioms log_error
end
end Periodic.CriticalAtanh

