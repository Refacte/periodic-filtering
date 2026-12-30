import EscapeOrbit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
namespace Periodic.EscapeBarrier
open EscapeOrbit
noncomputable section
set_option maxHeartbeats 900000
variable {a b z : ℝ} {k n : ℕ}

theorem derivative (hz : 0 < z) (n : ℕ) :
    HasDerivAt (fun v => yval v n) (tangent z n / z) z := by
  induction n with
  | zero => simpa [yval, tangent] using hasDerivAt_const z (0 : ℝ)
  | succ n ih =>
    have h := (((hasDerivAt_id' z).const_add (1:ℝ)).add (ih.pow 2)).div_const 2
    simp only [yval, f, tangent]
    convert h using 1
    norm_num
    field_simp
    ring

theorem first_floor (z : ℝ) (hk : 0 < k) : 1+z ≤ 2*yval z k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [yval, f]
    nlinarith [sq_nonneg (yval z k)]

/-- After one additional step from a crossing of four, the tangent
    dominates the orbit plus one. This affine barrier then doubles. -/
theorem barrier (hz : 0 ≤ z) (hy : 4 ≤ yval z k) (hkn : k+1 ≤ n) :
    (1+z)+2 ≤ yval z n ∧ 1/(2:ℝ)^(k+1) * 2^n * (yval z n+1) ≤ tangent z n := by
  induction n, hkn using Nat.le_induction with
  | base =>
    have hk : 0 < k := by
      by_contra! h
      have := Nat.eq_zero_of_le_zero h
      subst k
      norm_num [yval] at hy
    rw [div_mul_cancel₀ _ (show (2:ℝ)^(k+1) ≠ 0 by positivity), one_mul, yval, tangent, f]
    constructor
    · nlinarith [first_floor z hk]
    · nlinarith [mul_le_mul_of_nonneg_left (gain hz k) (positive hz k).1]
  | succ n hn ih =>
    obtain ⟨hy', hu⟩ := ih
    refine ⟨hy'.trans (monotone_step hz _), ?_⟩
    have h : 2*(f z (yval z n)+1) ≤ yval z n * (yval z n + 1) := by
      unfold f
      nlinarith
    rw [pow_succ _ n, yval, tangent]
    have hm := mul_le_mul_of_nonneg_left h
      (show (0:ℝ) ≤ 1/2^(k+1) * 2^n by positivity)
    linarith only [hm, mul_le_mul_of_nonneg_left hu (positive hz n).1, hz]

def offset (k n : ℕ) (z : ℝ) : ℝ :=
  Real.log (yval z n) / 2^n - 1/(2:ℝ)^(k+1) * Real.log z

theorem offset_grad (hz : 0 < z) (hy : 4 ≤ yval z k) (hkn : k+1 ≤ n) :
    DifferentiableAt ℝ (offset k n) z ∧ 0 ≤ deriv (offset k n) z := by
  obtain ⟨hy', hu⟩ := barrier hz.le hy hkn
  have hp : 0 < yval z n := by linarith only [hz,hy']
  have h := (((derivative hz n).log hp.ne').div_const ((2:ℝ)^n)).sub
    ((Real.hasDerivAt_log hz.ne').const_mul (1/(2:ℝ)^(k+1)))
  unfold offset
  refine ⟨h.differentiableAt, ?_⟩
  refine le_trans ?_ h.deriv.ge
  have hm : (0:ℝ) ≤ 1/2^(k+1) * 2^n := by positivity
  have hs : 1/(2:ℝ)^(k+1) * 2^n * yval z n ≤ tangent z n := by linarith only [hm,hu]
  apply sub_nonneg.mpr
  field_simp at hs ⊢
  linarith only [hs]

theorem finite_slope (ha : 0 < a) (hab : a ≤ b)
    (hy : ∀ v ∈ Set.Icc a b, 4 ≤ yval v k) (hkn : k+1 ≤ n) :
    1/(2:ℝ)^(k+1) * Real.log (b/a) ≤
      Real.log (yval b n) / 2^n - Real.log (yval a n) / 2^n := by
  have h (v : ℝ) (hv : v ∈ Set.Icc a b) :=
    offset_grad (ha.trans_le hv.1) (hy v hv) hkn
  have hm : MonotoneOn (offset k n) (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun v hv => (h v hv).1.continuousAt.continuousWithinAt)
      (fun v hv => (h v (interior_subset hv)).1.differentiableWithinAt)
      (fun v hv => (h v (interior_subset hv)).2)
  have he := hm (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  unfold offset at he
  rw [Real.log_div (ha.trans_le hab).ne' ha.ne']
  linarith only [he]

#print axioms derivative
#print axioms first_floor
#print axioms barrier
#print axioms offset_grad
#print axioms finite_slope
end
end Periodic.EscapeBarrier

