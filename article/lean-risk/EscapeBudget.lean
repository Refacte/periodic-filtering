import EscapeRound
namespace Periodic.EscapeBudget
noncomputable section
open Polynomial Finset Periodic.EscapeMajor Periodic.EscapeTail Periodic.EscapeRound
set_option maxHeartbeats 1000000
variable {x v t : ℝ} {j m k R P : ℕ}

theorem single (p q : Polynomial ℝ) (h : ∀ i, |p.coeff i| ≤ q.coeff i)
    (ht : 0 ≤ t) (i : ℕ) : |p.coeff i| * t^i ≤ q.eval t := by
  let n := q.natDegree + i + 1
  have hq : q.natDegree < n := by unfold n; omega
  have hi : i ∈ Finset.range n := by rw [Finset.mem_range]; unfold n; omega
  rw [eval_eq_sum_range' hq]
  apply le_trans (mul_le_mul_of_nonneg_right (h i) (by positivity : 0 ≤ t^i))
  exact Finset.single_le_sum (f := fun a => q.coeff a * t^a)
    (fun a _ => mul_nonneg ((abs_nonneg _).trans (h a)) (by positivity)) hi

/-- The whole interpolation table, including rows after the queried time. -/
theorem row (hx : |x| ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (hj : j ≤ m) (i : ℕ) :
    |(orbit v x j).coeff i| ≤ 2 * (4*((m:ℝ)+1))^i := by
  let t := 1/(4*((m:ℝ)+1))
  have ht : 0 ≤ t := by unfold t; positivity
  have h : 4*t*1*j ≤ 1 := by
    unfold t
    field_simp
    linarith [show (j:ℝ) ≤ m by exact_mod_cast hj]
  have ha := (single _ _ (majorant hv x j) ht i).trans
    (barrier hv (by simpa using hv') hx ht h)
  unfold t at ha
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, mul_one] at ha
  exact (div_le_iff₀ (by positivity)).mp ha

theorem sum_bound (hx : |x| ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (hj : j ≤ m) :
    |cut (orbit v x j) m| ≤ (m+1:ℝ)*(2*(4*((m:ℝ)+1))^m) := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _i ∈ Finset.range (m+1), 2*(4*((m:ℝ)+1))^m := by
      apply Finset.sum_le_sum
      intro i hi
      exact (row hx hv hv' hj i).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by norm_num))
    _ = _ := by simp

theorem size_power (m : ℕ) : (m:ℝ) + 1 ≤ 2^m := by
  exact_mod_cast (Nat.succ_le_iff.mpr (Nat.lt_two_pow_self (n := m)))

theorem sum_power (hx : |x| ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (hj : j ≤ m) :
    |cut (orbit v x j) m| ≤ (2:ℝ)^(m+1+(2+m)*m) := by
  apply le_trans (sum_bound hx hv hv' hj)
  rw [pow_add, pow_succ, pow_mul, pow_add, mul_assoc]
  have hm := size_power m
  have ha : 4*((m:ℝ)+1) ≤ 2^2*(2:ℝ)^m := by linarith
  exact mul_le_mul hm (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) ha m) (by norm_num)) (by positivity) (by positivity)

/-- Magnitude bound for the scaled row numerator A_j with M = 2^P. -/
theorem numerator (hx : |x| ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (hj : j ≤ m) (P : ℕ) :
    |(2:ℝ)^P * (2*2^P)^m * cut (orbit v x j) m| ≤
      2^(P + (P+1)*m + (m+1+(2+m)*m)) := by
  rw [abs_mul, abs_of_pos (by positivity), pow_add, pow_add (2:ℝ) P, pow_mul, pow_succ]
  rw [mul_comm ((2:ℝ)^P) 2]
  exact mul_le_mul_of_nonneg_left (sum_power hx hv hv' hj) (by positivity)

theorem depth_le (hk : 0 < k) (hR : R < 2^P) : depth R k ≤ P := by
  unfold depth
  rw [Nat.div_le_iff_le_mul hk]
  exact Nat.sub_le_sub_right (Nat.add_le_add_right
    ((Nat.size_le.mpr hR).trans (Nat.le_mul_of_pos_right P hk)) k) 1

theorem storage (hx : |x| ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) (hj : j ≤ m)
    (hm : m ≤ P) :
    |(2:ℝ)^P * (2*2^P)^m * cut (orbit v x j) m| ≤ 2^(2*P^2+5*P+1) := by
  apply le_trans (numerator hx hv hv' hj P)
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  nlinarith [Nat.mul_le_mul_left P hm, Nat.mul_le_mul hm hm]

#print axioms single
#print axioms row
#print axioms sum_bound
#print axioms size_power
#print axioms sum_power
#print axioms numerator
#print axioms depth_le
#print axioms storage
end
end Periodic.EscapeBudget
