import EvenBound
namespace Periodic.EvenDepth
noncomputable section
set_option maxHeartbeats 1600000

/-- Unscaled direct lower bound at an even site, separating incoming flux. -/
theorem direct {q X d h : ℝ} (hx : X ≤ 16*q) (hz : h ≤ X+d) :
    h-16*q ≤ d := by linarith

/-- The short arc contradiction for a prescribed positive site. Heights
are divided by the first moment on the target cell. -/
theorem incompatible {z t e x y r : ℝ} (hz : 0 < z) (hs : z ≤ 1/256)
    (ht : 0.827 < t) (he : 0 ≤ e) (hu : e ≤ z/8) (hx : -0.05 ≤ x)
    (hr : z/4 ≤ r) (low : t^2*r ≤ y)
    (high : (1-e)*y ≤ e*(1-x)) : False := by
  have p := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.827) ht.le 2)
    (show 0 ≤ r by linarith)
  have hy : 0.17*z < y := by linarith
  have h : (1-1/2048)*(0.17*z) ≤ (1-e)*y := by
    apply mul_le_mul _ hy.le (by positivity) <;> linarith
  nlinarith only [h,hu,high,hz,mul_le_mul_of_nonneg_left
    (show 1-x ≤ 1.05 by linarith) he]

theorem positive {z q X d : ℝ} (hz : 0 < z)
    (hq : q ≤ 4*z^4/2^23) (hx : X ≤ 16*q)
    (bad : X+d ≤ z^4/2^16 → ∃ t e x y r : ℝ,
      0.827 < t ∧ 0 ≤ e ∧ e ≤ z/8 ∧ -0.05 ≤ x ∧ z/4 ≤ r ∧
      t^2*r ≤ y ∧ (1-e)*y ≤ e*(1-x)) (hs : z ≤ 1/256) :
    z^4/2^17 < d := by
  have h : z^4/2^16 < X+d := by
    by_contra! hn
    obtain ⟨_,_,_,_,_,a,b,c,f,g,j,k⟩ := bad hn
    exact incompatible hz hs a b c f g j k
  linarith

/-- A singleton loses its extra candidate by the arc and density tests. -/
theorem exclude {b q H T z : ℝ} (hb : 0 ≤ b) (hq : b ≤ 5*q)
    (hu : q ≤ 4*z) (hd : H ≤ b^4) (ht : 0 ≤ T) (hw : T*z ≤ 8)
    (hs : z ≤ 1/2^55) (jump : 1.75 < H*T) : False := by
  have hz : 0 ≤ z := by linarith
  have a : b^4 ≤ (20*z)^4 := by gcongr; linarith
  have c := mul_le_mul_of_nonneg_right (hd.trans a) ht
  have d := mul_le_mul_of_nonneg_right hw (show 0 ≤ z^3 by positivity)
  have e : z^3 ≤ ((1:ℝ)/2^55)^3 := by gcongr
  linarith only [c,d,e,jump]

#print axioms direct
#print axioms incompatible
#print axioms positive
#print axioms exclude
end
end Periodic.EvenDepth
