import CenterMoment
namespace Periodic.CenterCube
noncomputable section
open CenterForm
set_option maxHeartbeats 2300000

theorem reverseFactor (h k c d : ℝ) :
    (12*d^2+h^2)*lower h k (2*(d-c)) - k*(h*c-k*d)^2 =
      k/12*(12*d*(c-d)-h*(h-k))^2 + h*(12*d^2+h^2)*(k-h)^2/6 := by
  unfold lower
  ring

theorem reverseWeight {h k d : ℝ} (hh : 0 ≤ h) (u : h ≤ k) (uk : k ≤ 1)
    (lo : 0 ≤ d) (hi : d ≤ 1-k/2) (c : ℝ) :
    k*(h*c-k*d)^2 ≤ 12*lower h k (2*(d-c)) := by
  have hk := hh.trans u
  have z : 12*d^2+h^2 ≤ 12 := by
    linarith only [pow_le_pow_left₀ lo hi 2,pow_le_pow_left₀ hh u 2,
      mul_le_mul_of_nonneg_left uk hk,hk]
  have p := mul_le_mul_of_nonneg_right z
    (show 0 ≤ lower h k (2*(d-c)) by unfold lower; positivity)
  exact le_trans (sub_nonneg.mp (by rw [reverseFactor]; positivity)) p

theorem cube {h k c d : ℝ} (hh : 0 ≤ h) (uh : h ≤ 1) (hk : 0 ≤ k) (uk : k ≤ 1)
    (lo : 0 ≤ c) (hi : c ≤ 1-h/2) (lp : 0 ≤ d) (up : d ≤ 1-k/2) :
    |h*c-k*d|^3 ≤ 12*lower h k (2*(d-c)) := by
  rw [pow_succ,sq_abs]
  rcases le_total h k with a|a
  · have q : |h*c-k*d| ≤ k := by
      apply abs_le.mpr
      constructor <;> linarith only [a,mul_nonneg hh lo,mul_nonneg hk lp,
        mul_le_mul_of_nonneg_left (show c ≤ 1 by linarith) hh,
        mul_le_mul_of_nonneg_left (show d ≤ 1 by linarith) hk]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right q (sq_nonneg _)).trans (reverseWeight hh a uk lp up c)
  · have q : |h*c-k*d| ≤ h := by
      apply abs_le.mpr
      constructor <;> linarith only [a,mul_nonneg hh lo,mul_nonneg hk lp,
        mul_le_mul_of_nonneg_left (show c ≤ 1 by linarith) hh,
        mul_le_mul_of_nonneg_left (show d ≤ 1 by linarith) hk]
    rw [mul_comm]
    apply le_trans (mul_le_mul_of_nonneg_right q (sq_nonneg _))
    apply le_trans (CenterMoment.weight hh uh hk uk lo hi d)
    exact mul_le_mul_of_nonneg_right (by norm_num) (by unfold lower; positivity)

/-- Empty first interval at the midpoint of the second. The ratio tends
to twelve as k decreases to zero. -/
theorem emptyRatio (k : ℝ) (hk : 0 < k) :
    |0*(1-k/2)-k*(1-k/2)|^3 / lower 0 k (2*((1-k/2)-(1-k/2))) =
      12*|1-k/2|^3 := by
  rw [zero_mul,zero_sub,abs_neg,abs_mul,abs_of_pos hk]
  unfold lower
  simp only [sub_self,sub_zero,mul_zero,add_zero]
  field_simp
  ring

#print axioms reverseFactor
#print axioms reverseWeight
#print axioms cube
#print axioms emptyRatio
end
end Periodic.CenterCube
