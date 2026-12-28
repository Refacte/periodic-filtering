import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Complex
namespace Filter111.Series
set_option maxHeartbeats 2000000

theorem expMargin {s l : ℝ} (hs : s < l) :
    ‖Real.exp (s-l)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
  linarith

theorem meshMajorant (C D s l : ℝ) (hs : s < l) :
    Summable fun n : ℕ => C * ((n:ℝ)+D) * Real.exp ((s-l)*n) := by
  have h := (summable_norm_pow_mul_geometric_of_norm_lt_one 1 (expMargin hs)).of_norm
  have g := (summable_norm_geometric_of_norm_lt_one (expMargin hs)).of_norm
  have t := (h.add (g.mul_left D)).mul_left C
  refine t.congr ?_
  intro n
  simp only [pow_one, mul_comm (s-l) (n:ℝ), Real.exp_nat_mul]
  ring

theorem meshHolomorphic (U : Set ℂ) (hU : IsOpen U)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (C D s l : ℝ) (hs : s < l)
    (bound : ∀ n z, z ∈ U →
      ‖f n z‖ ≤ C * ((n:ℝ)+D) * Real.exp ((s-l)*n)) :
    DifferentiableOn ℂ (fun z => ∑' n, f n z) U :=
  Complex.differentiableOn_tsum_of_summable_norm (meshMajorant C D s l hs) hf hU bound

theorem meshDerivative (U : Set ℂ) (hU : IsOpen U)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) U)
    (C D s l : ℝ) (hs : s < l)
    (bound : ∀ n z, z ∈ U →
      ‖f n z‖ ≤ C * ((n:ℝ)+D) * Real.exp ((s-l)*n))
    (z : ℂ) (hz : z ∈ U) :
    HasSum (fun n => deriv (f n) z) (deriv (fun w => ∑' n, f n w) z) :=
  Complex.hasSum_deriv_of_summable_norm (meshMajorant C D s l hs) hf hU bound hz

#print axioms expMargin
#print axioms meshMajorant
#print axioms meshHolomorphic
#print axioms meshDerivative
end Filter111.Series
end

