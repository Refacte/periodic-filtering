import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PoleGram
namespace Periodic.PoleUnit
noncomputable section
open MeasureTheory Real
set_option maxHeartbeats 2400000

def w (l : ℝ) := ∫ t in (0:ℝ)..1, t*(2:ℝ)^(-l*t)

theorem cont (l : ℝ) : Continuous (fun t : ℝ => t*(2:ℝ)^(-l*t)) := by
  have h : Continuous (fun t : ℝ => (2:ℝ)^(-l*t)) :=
    continuous_const.rpow (by fun_prop) (fun _ => Or.inl (by norm_num))
  exact continuous_id.mul h

theorem lower {l : ℝ} (hl : 1 ≤ l) : 1/(4*l^2) ≤ w l := by
  have hp : 0 < l := by linarith only [hl]
  have ha : 0 ≤ 1/l := by positivity
  have hb : 1/l ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  have hx : (∫ t in (0:ℝ)..1/l, t*(1/2:ℝ)) ≤ ∫ t in (0:ℝ)..1/l, t*(2:ℝ)^(-l*t) :=
    intervalIntegral.integral_mono_on ha
    ((continuous_id.mul (continuous_const (y:=(1/2:ℝ)))).intervalIntegrable _ _)
    ((cont l).intervalIntegrable _ _) (fun t ht => by
       have h : -1 ≤ -l*t := by
         have a := (le_div_iff₀ hp).mp ht.2
         linarith only [a]
       apply mul_le_mul_of_nonneg_left _ ht.1
       have z := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h
       norm_num at z
       simpa only [one_div,neg_mul] using z)
  have hn : 0 ≤ ∫ t in 1/l..1, t*(2:ℝ)^(-l*t) :=
    intervalIntegral.integral_nonneg hb fun t ht => mul_nonneg (ha.trans ht.1) (by positivity)
  unfold w
  rw [← intervalIntegral.integral_add_adjacent_intervals ((cont l).intervalIntegrable _ _)
    ((cont l).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_mul_const,integral_id,zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero] at hx
  rw [show 1/(4*l^2) = (1/l)^2/2*(1/2) by ring]
  exact le_add_of_le_of_nonneg hx hn

theorem exactCell (l u : ℝ) (hw : w l ≠ 0) :
    (∫ t in (0:ℝ)..1, t*((2:ℝ)^(u-l*t)/w l)) = 2^u := by
  have eq (t : ℝ) : t*((2:ℝ)^(u-l*t)/w l) = (t*(2:ℝ)^(-l*t))*(2^u/w l) := by
    rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2),neg_mul]
    ring
  simp_rw [eq]
  rw [intervalIntegral.integral_mul_const]
  change w l * (2^u/w l) = _
  field_simp

#print axioms cont
#print axioms lower
#print axioms exactCell
end
end Periodic.PoleUnit
