import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Filter79.Stationary
open Real Set
set_option maxHeartbeats 800000

theorem matching {a p : ℝ} (hr : a < 1) :
    (1-2*(1-a)*(1-p) = a^2*(1+2*p*(1-a))) ↔ 2*p*(1+a) = 1 := by
  have pos : 0 < (1-a)^2 := sq_pos_of_pos (by linarith)
  have id : 1-2*(1-a)*(1-p)-a^2*(1+2*p*(1-a)) =
      (1-a)^2*(2*p*(1+a)-1) := by ring
  rw [← sub_eq_zero,id,mul_eq_zero]
  simp [ne_of_gt pos, sub_eq_zero]

theorem switches {a p : ℝ} (ha : 0 < a) (hr : a < 1) (h : 2*p*(1+a)=1) :
    1/4 < p ∧ p+1/2 < 1 := by
  have hp : 0 < p := by
    by_contra! h'
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h' ha.le]
  constructor <;> nlinarith

theorem secant {a p : ℝ} (h : 2*p*(1+a)=1) :
    (1+2*p*(1-a))*(1+a)=2 := by
  linear_combination (1-a)*h

theorem factor {r v : ℝ} (hr : 0 < r) (hv : v ≤ 0) :
    2 * exp (-r * (1/4-v)) ≤ 1 + exp (-r/2) := by
  have h := exp_le_exp.mpr (show -r*(1/4-v) ≤ -r/4 by nlinarith)
  rw [show -r/2 = -r/4 + -r/4 by ring, exp_add]
  nlinarith [sq_nonneg (exp (-r/4)-1)]

theorem remainder {b x : ℝ} (hb : 0 ≤ b) (h : b ≤ 1) (hx : b*exp x ≤ 1) :
    0 ≤ b*(exp x-1-x) ∧ b*(exp x-1-x) ≤ x^2/2 := by
  refine ⟨mul_nonneg hb (by linarith [add_one_le_exp x]), ?_⟩
  let f := fun t : ℝ => t^2/2 - b*(exp t-1-t)
  have df : ∀ t, HasDerivAt f (t-b*(exp t-1)) t := by
    intro t
    dsimp [f]
    convert (((hasDerivAt_id' t).pow 2).div_const (2 : ℝ)).sub
      ((((hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id' t)).const_mul b) using 1
    ring
  have dif : Differentiable ℝ f := fun t => (df t).differentiableAt
  have goal : f 0 ≤ f x := by
    rcases le_total 0 x with hp|hn
    · have mon : MonotoneOn f (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) dif.continuous.continuousOn dif.differentiableOn
        intro t ht
        obtain ⟨l,r⟩ := interior_subset ht
        rw [(df t).deriv]
        have e : b * exp t ≤ 1 := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr r) hb).trans hx
        have k := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (mul_nonneg hb (exp_pos t).le)
        rw [mul_assoc b (exp t) (exp (-t)), ← exp_add, add_neg_cancel, exp_zero] at k
        nlinarith [mul_le_mul_of_nonneg_left e l]
      exact mon (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp) hp
    · have mon : AntitoneOn f (Icc x 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) dif.continuous.continuousOn dif.differentiableOn
        intro t ht
        have r := (interior_subset ht).2
        rw [(df t).deriv]
        nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp t) hb]
      exact mon (left_mem_Icc.mpr hn) (right_mem_Icc.mpr hn) hn
  dsimp [f] at goal
  rw [exp_zero] at goal
  linarith

theorem variance {r v u b n : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hn : 0 ≤ n)
    (h : b ≤ 1) (hx : b*exp (r*(v-u)) ≤ 1) :
    n/r^2*(b*(exp (r*(v-u))-1-r*(v-u))) ≤ n*(v-u)^2/2 := by
  apply le_trans (mul_le_mul_of_nonneg_left (remainder hb h hx).2
    (div_nonneg hn (sq_nonneg r)))
  exact le_of_eq (by field_simp)

#print axioms matching
#print axioms switches
#print axioms secant
#print axioms factor
#print axioms remainder
#print axioms variance
end Filter79.Stationary
end
