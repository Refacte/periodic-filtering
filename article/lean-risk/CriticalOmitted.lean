import CriticalRadius
import CriticalTriangle
namespace Periodic.CriticalOmitted
open Finset CriticalDegree CriticalTriangle CriticalRadius CriticalChains
noncomputable section
set_option maxHeartbeats 1200000
variable {p : ℕ → ℝ} {m i j : ℕ} {x : ℝ}

theorem term_bound (hp : Recurrence p m) (hm : 1 ≤ m) (hi : i ≤ m)
    (hj : m+1-i ≤ j) (hx : m*|x| ≤ 1) :
    |piece p x i j| ≤ (1 / (2*(m:ℝ)) * (m*|x|)^(m+2)) * (1/2:ℝ)^(j+1) := by
  unfold piece
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i.choose (j+1)))]
  calc
    _ ≤ (m:ℝ)^i/(2*m) * |x|^i * ((|x|/2)^(j+1)*m^(j+1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (coefficient hp hm hi) (by positivity))
        (mul_le_mul_of_nonneg_left (binomial hi _) (by positivity)) (by positivity) (by positivity)
    _ = (1 / (2*(m:ℝ)) * (m*|x|)^(i+(j+1))) * (1/2:ℝ)^(j+1) := by
      rw [pow_add ((m:ℝ)*|x|) i (j+1), mul_pow, mul_pow, show |x|/2 = |x| * (1/2:ℝ) by ring, mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_of_le_one (by positivity) hx (by omega)

theorem row_bound (hp : Recurrence p m) (hm : 1 ≤ m) (hi : i ≤ m) (hx : m*|x| ≤ 1) :
    |(∑ j ∈ range (m+1), piece p x i j) - ∑ j ∈ range (m+1-i), piece p x i j| ≤
      1/(2*(m:ℝ)) * (m*|x|)^(m+2) := by
  let s := range (m+1) \ range (m+1-i)
  let c := 1/(2*(m:ℝ)) * (m*|x|)^(m+2)
  have hc : 0 ≤ c := by unfold c; positivity
  rw [← sum_sdiff_eq_sub (range_mono (Nat.sub_le (m+1) i))]
  calc
    _ ≤ ∑ j ∈ s, |piece p x i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, c * (1/2:ℝ)^(j+1) := by
      apply sum_le_sum
      intro j hj
      have h := (mem_sdiff.mp hj).2
      simp only [mem_range, not_lt] at h
      exact term_bound hp hm hi h hx
    _ = c * (∑ j ∈ s, (1/2:ℝ)^(j+1)) := (mul_sum _ _ _).symm
    _ ≤ c * (∑ j ∈ range (m+1), (1/2:ℝ)^(j+1)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i _ _ => by positivity)
    _ ≤ c := mul_le_of_le_one_right hc (geometric _)

theorem omitted (hp : Recurrence p m) (hm : 1 ≤ m) (hx : m*|x| ≤ 1) :
    |poly p m (F x) - poly p m x - trunc m x| ≤ (m*|x|)^(m+2) := by
  rw [difference, triangle hp, ← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum (fun i hi => row_bound hp hm
    (Nat.le_of_lt_succ (mem_range.mp hi)) hx))
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ, ← mul_assoc]
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  apply mul_le_of_le_one_left (by positivity)
  rw [← mul_div_assoc, div_le_one (by positivity)]
  linarith

#print axioms term_bound
#print axioms row_bound
#print axioms omitted
end
end Periodic.CriticalOmitted

