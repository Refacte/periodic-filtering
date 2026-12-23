import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter76.Probe

theorem ramp (a b l r : ℝ) :
    (∫ u in l..r, 2*(a-u*b)) = 2*a*(r-l)-b*(r^2-l^2) := by
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => u*(2*a)-u^2*b) (2*(a-x*b)) x := by
    have h := hasDerivAt_id' x
    convert (h.mul_const (2*a)).sub ((h.pow 2).mul_const b) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

theorem cancel (x y m n d R : ℝ) :
    (∫ u in (0:ℝ)..R, 2*(x-u*(m+d))) +
    (∫ u in (0:ℝ)..R, 2*(y-u*(n-d))) = 2*R*(x+y)-R^2*(m+n) := by
  rw [ramp,ramp]
  ring

theorem crossing (x y m n d R s c : ℝ) :
    (∫ u in (0:ℝ)..R, 2*(x-u*(m+d))) +
    (∫ u in (0:ℝ)..s, 2*(y-u*(n-d))) +
    (∫ u in s..R, 2*(y+s*c-u*(n-d+c))) =
    2*R*(x+y)-R^2*(m+n)-c*(R-s)^2 := by
  rw [ramp,ramp,ramp]
  ring

theorem localized {loss : ℝ → ℝ} {a b u v : ℝ}
    (hi : u ≤ v) (hf : Continuous loss)
    (hs : ∀ y ∈ Set.Ioo u v, 2*(a-y*b) ≤ loss y) :
    2*a*(v-u)-b*(v^2-u^2) ≤ ∫ y in u..v, loss y := by
  rw [← ramp]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hi
    (Continuous.intervalIntegrable (by fun_prop) _ _) (hf.intervalIntegrable _ _) hs

#print axioms ramp
#print axioms cancel
#print axioms crossing
#print axioms localized
end Filter76.Probe
end
