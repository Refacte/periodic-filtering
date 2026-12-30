import PoleSeries
namespace Periodic.PoleDecay
noncomputable section
open PoleSchedule PoleSeries Finset
set_option maxHeartbeats 2000000

/-- Dominating contribution of a rate that has decayed at least one cell. -/
def rem (a : ℕ) : ℝ := 4*(a:ℝ)^2 / 2^a

theorem step (a : ℕ) (ha : 31 ≤ a) :
    rem (a+1) ≤ rem a ∧ rem (a+2) ≤ rem a * (1/2) := by
  have h : (31:ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : ((a:ℝ)+1)^2 ≤ 2*(a:ℝ)^2 := by
    linarith only [sq_nonneg ((a:ℝ)-2),h]
  have h₂ : ((a:ℝ)+2)^2 ≤ 2*(a:ℝ)^2 := by
    linarith only [mul_nonneg (show 0 ≤ (a:ℝ)-5 by linarith only [h])
      (show 0 ≤ (a:ℝ)+1 by linarith only [h]),h]
  unfold rem
  push_cast
  rw [pow_add,pow_add]
  constructor
  · rw [← div_div,div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith only [h₁]) (by positivity)
  · rw [← div_div,div_right_comm,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [h₂]) (by positivity)

theorem decay (i a : ℕ) (ha : 62+2*i ≤ a) :
    rem a ≤ 0.005*(1/2:ℝ)^i := by
  have h : rem (62+2*i) ≤ 0.005*(1/2:ℝ)^i := by
    clear ha
    induction i with
    | zero => norm_num [rem]
    | succ j ih =>
      rw [show 62+2*(j+1)=62+2*j+2 by omega,pow_succ,← mul_assoc]
      exact (step (62+2*j) (by omega)).2.trans (mul_le_mul_of_nonneg_right ih (by norm_num))
  induction a,ha using Nat.le_induction with
  | base => exact h
  | succ a hn ih => exact (step a (by omega)).1.trans ih

theorem total (n : ℕ) :
    ∑ i ∈ range n, rem (rate i) ≤ 0.01*(1-(1/2:ℝ)^n) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith only [ih,decay n (rate n) (rates n)]

theorem uniform (n : ℕ) : ∑ i ∈ range n, rem (rate i) ≤ 0.01 := by
  linarith only [total n,show (0:ℝ) ≤ (1/2)^n by positivity]

theorem tight (l : ℕ) (h : 31 ≤ l) : rem l ≤ 0.0001 := by
  induction l,h using Nat.le_induction with
  | base => norm_num [rem]
  | succ l h ih => exact (step l h).1.trans ih

theorem small (l : ℕ) (h : 62 ≤ l) : (l:ℝ)^2/(2:ℝ)^l ≤ 0.0001 := by
  have t := tight l (by omega)
  unfold rem at t
  rw [mul_div_assoc] at t
  linarith only [t]

theorem midpoint (l : ℕ) (h : 62 ≤ l) :
    4*(l:ℝ)^2/(2:ℝ)^(l/2) < 0.001 := by
  have t := tight (l/2) (by omega)
  unfold rem at t
  have u : (l:ℝ) ≤ 3*↑(l/2:ℕ) := by exact_mod_cast (show l ≤ 3*(l/2) by omega)
  have m := pow_le_pow_left₀ (Nat.cast_nonneg _) u 2
  have s : (4:ℝ)*l^2 ≤ 9*(4*↑(l/2:ℕ)^2) := by linarith only [m]
  have v := div_le_div_of_nonneg_right s (show (0:ℝ) ≤ 2^(l/2) by positivity)
  rw [mul_div_assoc 9] at v
  linarith only [v,t]

#print axioms step
#print axioms decay
#print axioms total
#print axioms uniform
#print axioms tight
#print axioms small
#print axioms midpoint
end
end Periodic.PoleDecay
