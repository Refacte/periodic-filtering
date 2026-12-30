import PoleDrop
namespace Periodic.PoleTight
noncomputable section
set_option maxHeartbeats 1200000

theorem entry {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ≤ 0.30)
    (hd : 0 ≤ d) (bal : a^2 + b^2 = 1+2*d) (hs : 0.027 ≤ 1-a) :
    0.2308 < b ∧ 0.40833 < 2*b-b^2+d ∧ 0.237 < (2-a)*b ∧ 1.256 < 2-a+b := by
  have g : 0.2308 < b := by
    by_contra! hn
    nlinarith [mul_nonneg (show 0 ≤ 0.973-a by linarith) (show 0 ≤ 0.973+a by linarith),
      mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 0.2308+b by linarith)]
  exact ⟨g, by nlinarith [mul_pos (sub_pos.mpr g) (show 0 < 2-0.2308-b by linarith)],
    by nlinarith [mul_nonneg (show 0 ≤ 1-a-0.027 by linarith) hb],by linarith⟩

theorem test {T H : ℝ} (h : 0 ≤ H) (hh : H ≤ 0.000729)
    (jump : 1.75 < H*T) : 2400 < T := by
  by_contra! hu
  linarith [mul_le_mul_of_nonneg_left hu h]

theorem small : (0.000729:ℝ)^4/2 < 1.413/10^13 ∧
    ((0.000729:ℝ)^4/2)^4/2 < 1.989/10^52 := by
  norm_num

#print axioms entry
#print axioms test
#print axioms small
end
end Periodic.PoleTight
