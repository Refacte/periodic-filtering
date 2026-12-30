import CenterBound
namespace Periodic.CenterMoment
noncomputable section
open Set MeasureTheory CenterForm
open scoped symmDiff
set_option maxHeartbeats 2200000

theorem endpoint {h k c : ℝ} (hh : 0 ≤ h) (uh : h ≤ 1) (uk : k ≤ 1)
    (lo : 0 ≤ c) (hi : c ≤ 1-h/2) :
    6*c^2 + h*k ≤ 6 := by
  linarith only [pow_le_pow_left₀ lo hi 2,mul_le_mul_of_nonneg_left uk hh,
    mul_le_mul_of_nonneg_left uh hh,hh]

theorem factor (h k c d : ℝ) :
    (6*c^2+h*k)*lower h k (2*(d-c)) - h*(h*c-k*d)^2 =
      k/6*(6*c*(c-d)-h*(h-k))^2 + k*(6*c^2+h*k)*(k-h)^2/12 := by
  unfold lower
  ring

theorem weight {h k c : ℝ} (hh : 0 ≤ h) (uh : h ≤ 1) (hk : 0 ≤ k) (uk : k ≤ 1)
    (lo : 0 ≤ c) (hi : c ≤ 1-h/2) (d : ℝ) :
    h*(h*c-k*d)^2 ≤ 6*lower h k (2*(d-c)) := by
  have z := mul_le_mul_of_nonneg_right (endpoint hh uh uk lo hi)
    (show 0 ≤ lower h k (2*(d-c)) by unfold lower; positivity)
  exact le_trans (sub_nonneg.mp (by rw [factor]; positivity)) z

/-- The bound controls the actual first moments of the intervals. Reflect
to use the decreasing hat without losing the constant. -/
theorem bothWeights {Y D W : ℝ → ℝ} {P l r a b : ℝ}
    (c : Local.Cell Y D W) (hp : 0 ≤ P) (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t)
    (s : CenterFloor.Support Y l r) (h : 0 ≤ a) (e : a ≤ b) (k : b ≤ 1) :
    let R := (r^2-l^2)/2 - (b^2-a^2)/2
    let L := (r-l)-(b-a)-R
    P*(r-l)*(max (R^2) (L^2)) ≤ 6*(2*∫ t in Icc l r ∆ Icc a b, |Y t|) := by
  obtain ⟨i,j,o⟩ := CenterFloor.order s
  have q := CenterBound.directed c hp p s h e k
  have m (x : ℝ) := weight (c:=x) (sub_nonneg.mpr j) (show r-l ≤ 1 by linarith)
    (sub_nonneg.mpr e) (show b-a ≤ 1 by linarith)
  have v := m _ (show 0 ≤ (l+r)/2 by linarith) (by linarith) ((a+b)/2)
  have w := m _ (show 0 ≤ 1-(l+r)/2 by linarith) (by linarith) (1-(a+b)/2)
  have z : lower (r-l) (b-a) (2*((a+b)/2-(l+r)/2)) = lower (r-l) (b-a) (a+b-(l+r)) := by
    unfold lower; ring
  have u : lower (r-l) (b-a) (2*((1-(a+b)/2)-(1-(l+r)/2))) = lower (r-l) (b-a) (a+b-(l+r)) := by
    unfold lower; ring
  rw [z] at v
  rw [u] at w
  dsimp only
  rw [mul_max_of_nonneg _ _ (mul_nonneg hp (sub_nonneg.mpr j))]
  exact max_le (by linarith only [q,mul_le_mul_of_nonneg_left v hp])
    (by linarith only [q,mul_le_mul_of_nonneg_left w hp])

#print axioms endpoint
#print axioms factor
#print axioms weight
#print axioms bothWeights
end
end Periodic.CenterMoment
