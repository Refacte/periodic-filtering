import LogScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Periodic.SoftCorner
noncomputable section
set_option maxHeartbeats 2000000

/-- Complementary trials may have either sign in the multiplier or
the slack. B bounds the true slack, not the trial slack. -/
theorem corner {u D x y B : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (bx : x ≤ B)
    (hd : D*x = 0) (hu : u*y = 0) :
    (u-D)*(y-x) ≤ max (-u) 0 * B + D * max (-y) 0 := by
  have f := mul_le_mul (le_max_left (-u) 0) bx hx (le_max_right _ _)
  have g := mul_le_mul_of_nonneg_left (le_max_left (-y) 0) hD
  linarith only [f,g,hd,hu]

/-- The same estimate with a residual allowance for imperfect complementarity. -/
theorem corner_approx {u D x y B : ℝ} (hD : 0 ≤ D) (hx : 0 ≤ x) (bx : x ≤ B)
    (hd : D*x = 0) :
    (u-D)*(y-x) ≤ max (u*y) 0 + max (-u) 0 * B + D * max (-y) 0 := by
  have f := mul_le_mul (le_max_left (-u) 0) bx hx (le_max_right _ _)
  have g := mul_le_mul_of_nonneg_left (le_max_left (-y) 0) hD
  linarith only [f,g,hd,le_max_left (u*y) 0]

/-- A checked rational coefficient c with P*c^3 ≥ 32
bounds the inactive multiplier by c times the cube root of energy. -/
theorem inactive {P c e D : ℝ} (hp : 0 < P) (he : 0 ≤ e)
    (hc : 0 ≤ c) (h : P*D^3 ≤ 32*e^3) (coef : 32 ≤ P*c^3) :
    D ≤ c*e := by
  by_contra! hf
  have g := pow_lt_pow_left₀ hf (mul_nonneg hc he) (by decide : (3:ℕ) ≠ 0)
  have f := mul_lt_mul_of_pos_left g hp
  rw [mul_pow] at f
  linarith only [h,f,mul_le_mul_of_nonneg_right coef (pow_nonneg he 3)]

theorem cube {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

/-- A sharper quadratic bound, also valid when A or T vanishes. -/
theorem quadratic {e a T : ℝ} (he : 0 ≤ e) (ha : 0 ≤ a) (ht : 0 ≤ T)
    (h : e^3 ≤ a^3 + T*e) : e^2 ≤ a^2 + T := by
  rcases le_or_gt e a with f|f
  · linarith only [pow_le_pow_left₀ he f 2,ht]
  apply le_of_mul_le_mul_right _ (ha.trans_lt f)
  linarith only [h,mul_le_mul_of_nonneg_left f.le (sq_nonneg a)]

theorem sharp_root {E A T : ℝ} (he : 0 ≤ E) (ha : 0 ≤ A) (ht : 0 ≤ T)
    (h : E ≤ A + T*E^(1/3:ℝ)) :
    E^(1/3:ℝ) ≤ Real.sqrt ((A^(1/3:ℝ))^2 + T) := by
  apply Real.le_sqrt_of_sq_le
  apply quadratic (Real.rpow_nonneg he _) (Real.rpow_nonneg ha _) ht
  rw [cube he,cube ha]
  exact h

theorem additive_root {E A T : ℝ} (he : 0 ≤ E) (ha : 0 ≤ A) (ht : 0 ≤ T)
    (h : E ≤ A + T*E^(1/3:ℝ)) :
    E^(1/3:ℝ) ≤ A^(1/3:ℝ) + Real.sqrt T := by
  apply le_trans (sharp_root he ha ht h)
  apply (Real.sqrt_le_iff).2
  have k := mul_nonneg (Real.rpow_nonneg ha ((1:ℝ)/3)) (Real.sqrt_nonneg T)
  exact ⟨by positivity,by linarith only [Real.sq_sqrt ht,k]⟩

/-- Exact comparison at any strictly positive proposed radius. -/
theorem certify {e A T r : ℝ} (hr : 0 < r) (ha : 0 ≤ A)
    (h : e^3 ≤ A+T*e) (test : A+T*r ≤ r^3) : e ≤ r := by
  by_contra! f
  have g : T ≤ r^2 := by
    apply le_of_mul_le_mul_right _ hr
    linarith only [ha,test]
  have diff := mul_le_mul_of_nonneg_right g (sub_nonneg.mpr f.le)
  have bigger := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ f hr.le (by decide : (2:ℕ) ≠ 0))
    (hr.trans f)
  linarith only [h,test,diff,bigger]

/-- Use the monotone incoming value at the trial join. G at the true
join only enters via its fixed-terminal discrepancy bound. -/
theorem incoming {G : ℝ → ℝ} (mono : Monotone G) {x y w W δ : ℝ}
    (size : |y-x| ≤ W) (loss : |w-G x| ≤ δ) :
    (w-G y)*(y-x) ≤ δ*W := by
  have g : 0 ≤ (G y-G x)*(y-x) := by
    rcases le_total x y with u|u
    · exact mul_nonneg (sub_nonneg.mpr (mono u)) (sub_nonneg.mpr u)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (mono u)) (sub_nonpos.mpr u)
  have f := mul_le_mul loss size (abs_nonneg _) ((abs_nonneg _).trans loss)
  rw [← abs_mul] at f
  linarith only [g,(le_abs_self _).trans f]

/-- Combine the two incident disagreement lengths when using a primal
objective gap. Each contribution is twice a single absolute integral. -/
theorem primal {P a b A B gap : ℝ} (hP : 0 < P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : P*a^3 ≤ 16*A) (h2 : P*b^3 ≤ 16*B) (h : A+B ≤ gap) :
    P*(a+b)^3 ≤ 64*gap := by
  have f : (a+b)^3 ≤ 4*(a^3+b^3) := by
    nlinarith only [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]
  linarith only [h1,h2,h,mul_le_mul_of_nonneg_left f hP.le]

#print axioms corner
#print axioms corner_approx
#print axioms inactive
#print axioms cube
#print axioms quadratic
#print axioms sharp_root
#print axioms additive_root
#print axioms certify
#print axioms incoming
#print axioms primal
end
end Periodic.SoftCorner
