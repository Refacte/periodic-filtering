import PhaseCell
namespace Periodic.EscapeOrbit
noncomputable section
set_option maxHeartbeats 900000
variable {x y u z p q e t d : ℝ}

def f (z x : ℝ) : ℝ := (1+z+x^2)/2

def yval (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => f z (yval z k)

/-- Scaled tangent recurrence. The initial iterate has index zero here. -/
def tangent (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => yval z k * tangent z k + z/2

theorem monotone_step (hz : 0 ≤ z) (x : ℝ) : x ≤ f z x := by
  unfold f
  nlinarith [sq_nonneg (x-1)]

theorem positive (hz : 0 ≤ z) (k : ℕ) : 0 ≤ yval z k ∧ 0 ≤ tangent z k := by
  induction k with
  | zero => simp [yval, tangent]
  | succ k ih =>
    rw [yval, tangent]
    exact ⟨ih.1.trans (monotone_step hz _), add_nonneg (mul_nonneg ih.1 ih.2) (by positivity)⟩

theorem gain (hz : 0 ≤ z) (k : ℕ) : yval z k - 1 ≤ tangent z k := by
  induction k with
  | zero => simp [yval, tangent]
  | succ k ih =>
    have hh := positive hz k
    rw [yval, tangent, f]
    by_cases h : yval z k ≤ 1
    · nlinarith [hh.1, mul_nonneg hh.1 hh.2]
    · nlinarith [sq_nonneg (yval z k - 1), mul_le_mul_of_nonneg_left ih hh.1]

theorem doubling (u : ℝ) (hz : 0 ≤ z) (hx : 4 ≤ x) :
    2*x ≤ f z x ∧ x*u ≤ x*u + z/2 := by
  unfold f
  constructor <;> nlinarith

theorem defect (eq : 2*y-p*y^2=1+z+(1-p)*x^2) :
    (y-x)*(2-p*(x+y))=(x-1)^2+z ∧
    f z x=y*(1-p*y/2)+p*x^2/2 := by
  unfold f
  constructor
  · linear_combination eq
  · linear_combination -eq/2

theorem sandwich (hp : 0 ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y)
    (ht : 0 ≤ t) (hb : t*(2-p*(x+y)) ≥ 2)
    (eq : 2*y-p*y^2=1+z+(1-p)*x^2) :
    f z x ≤ y ∧ 1+t*(y-1) ≤ f (t^2*z) (1+t*(x-1)) := by
  obtain ⟨a,b⟩ := defect eq
  constructor
  · rw [b]
    nlinarith [mul_nonneg hp (sub_nonneg.mpr (pow_le_pow_left₀ hx hxy 2))]
  · have h := mul_le_mul_of_nonneg_left hb (mul_nonneg ht (sub_nonneg.mpr hxy))
    unfold f
    nlinarith only [h,congrArg (fun v : ℝ => t^2*v) a]

theorem scaling (hq : q = 1-p) (eq : q*(p*x)^2 + p*(1-p*y)^2 = p*q-p^2*z)
    (hp : 0 < p) : 2*y-p*y^2=1+z+(1-p)*x^2 := by
  subst q
  apply mul_left_cancel₀ (show p^2 ≠ 0 by positivity)
  linear_combination -eq

theorem tail_ratio (hp : 0 ≤ p) (hq : q = 1-p) (hx : 1 ≤ x) :
    3*(1-2*p*x) ≤ 1+2*q*x := by
  subst q
  nlinarith

#print axioms monotone_step
#print axioms positive
#print axioms gain
#print axioms doubling
#print axioms defect
#print axioms sandwich
#print axioms scaling
#print axioms tail_ratio
end
end Periodic.EscapeOrbit
