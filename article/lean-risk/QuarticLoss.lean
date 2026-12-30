import QuarticRows
namespace Periodic.QuarticLoss
open QuarticMass QuarticRows
noncomputable section
set_option maxHeartbeats 1500000
variable {u v : ℝ}

/-- A charge is present only on retained starts. The weight term is
    charged once at each index, even where a start is omitted. -/
def charge (v : ℝ) (k i : ℕ) : ℝ := if i < k then v else 0
def bound (v u : ℝ) (k i : ℕ) : ℝ :=
  (M*weight u + A*u^2 + B*charge v k i)*v^4

theorem kept {x y : ℝ} {k i : ℕ} (hi : i < k)
    (hx : |x| ≤ R4*weight u*v^4)
    (hy : |y| ≤ (A*u^2+B*v)*v^4) :
    |x+y| ≤ bound v u k i := by
  have hp : 0 ≤ weight u := by unfold weight ratio; positivity
  have h := mul_le_mul_of_nonneg_right retained (show 0 ≤ weight u*v^4 by positivity)
  rw [bound,charge,if_pos hi]
  linarith only [abs_add_le x y,hx,hy,h]

theorem missing {x : ℝ} {k i : ℕ} (hi : k ≤ i)
    (hx : |x| ≤ Rc*weight u*v^4) : |x| ≤ bound v u k i := by
  have hp : 0 ≤ weight u := by unfold weight ratio; positivity
  have h := mul_le_mul_of_nonneg_right omitted (show 0 ≤ weight u*v^4 by positivity)
  rw [bound,charge,if_neg (not_lt.mpr hi)]
  linarith only [hx,h,mul_nonneg nonneg.1 (show 0 ≤ u^2*v^4 by positivity)]

theorem convert_power {c : ℝ} (hc : 0 ≤ c) (hv : 0 ≤ v)
    (hu : u^2 ≤ 3*v) {k j : ℕ} (he : k+j=4) :
    c*u^(2+2*k)*ratio u*v^j ≤ 3^k*c*weight u*v^4 := by
  have h := pow_le_pow_left₀ (sq_nonneg u) hu k
  have hr : 0 ≤ ratio u := by unfold ratio; positivity
  calc
    _ = (u^2)^k * (c*weight u*v^j) := by rw [pow_add,pow_mul,weight]; ring
    _ ≤ (3*v)^k * (c*weight u*v^j) :=
      mul_le_mul_of_nonneg_right h (by unfold weight; positivity)
    _ = _ := by rw [mul_pow,← he,pow_add]; ring

/-- The four omitted Taylor coefficients use the critical sites only.
    This is the source of 81, 27, 9 and 3. -/
theorem cut {x₀ x₁ x₂ x₃ : ℝ} (hv : 0 ≤ v) (hu : u^2 ≤ 3*v)
    (h₀ : |x₀| ≤ D 0 0*u^10*ratio u)
    (h₁ : |x₁| ≤ R1*u^8*ratio u)
    (h₂ : |x₂| ≤ R2*u^6*ratio u)
    (h₃ : |x₃| ≤ R3*u^4*ratio u) :
    |x₀+x₁*v+x₂*v^2+x₃*v^3| ≤ Rc*weight u*v^4 := by
  have a := convert_power layers.1 hv hu (by decide : 4+0=4)
  have b := convert_power layers.2.1 hv hu (by decide : 3+1=4)
  have c := convert_power layers.2.2.1 hv hu (by decide : 2+2=4)
  have d := convert_power layers.2.2.2 hv hu (by decide : 1+3=4)
  norm_num at a b c d
  have h1 : |x₁*v| ≤ R1*u^8*ratio u*v := by
    rw [abs_mul,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_right h₁ hv
  have h2 : |x₂*v^2| ≤ R2*u^6*ratio u*v^2 := by
    rw [abs_mul,abs_pow,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  have h3 : |x₃*v^3| ≤ R3*u^4*ratio u*v^3 := by
    rw [abs_mul,abs_pow,abs_of_nonneg hv]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)
  unfold Rc
  linarith only [a,b,c,d,h₀,h1,h2,h3,abs_add_le x₀ (x₁*v),
    abs_add_le (x₀+x₁*v) (x₂*v^2),abs_add_le (x₀+x₁*v+x₂*v^2) (x₃*v^3)]

#print axioms kept
#print axioms missing
#print axioms convert_power
#print axioms cut
end
end Periodic.QuarticLoss

