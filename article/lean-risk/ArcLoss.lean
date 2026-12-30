import SparseKernel

namespace Periodic.ArcLoss
noncomputable section
open Local SparseKernel MeasureTheory Set
set_option maxHeartbeats 2400000

variable {K : ℝ → ℝ} {a b l r L : ℝ}

def allowance (K : ℝ → ℝ) (L a b : ℝ) :=
  2*|K a| * |b-a| + L*(b-a)^2

/-- Exact integration of the triangular slope allowance, in both orders. -/
theorem strip (hc : Continuous K)
    (lip : ∀ t ∈ uIcc a b, |K t| ≤ |K a| + L*|t-a|) :
    2*|∫ t in a..b, K t| ≤ allowance K L a b := by
  unfold allowance
  rcases le_total a b with h|h
  · rw [uIcc_of_le h] at lip
    have k : |∫ t in a..b, K t| ≤
        ∫ t in a..b, line (|K a|-L*a) (|K a|+L*(1-a)) t := by
      apply (intervalIntegral.abs_integral_le_integral_abs h).trans
      apply intervalIntegral.integral_mono_on h (hc.abs.intervalIntegrable _ _)
        ((line_cont _ _).intervalIntegrable _ _)
      intro t ht
      have z := lip t ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at z
      unfold line
      linarith only [z]
    rw [line_int] at k
    rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [k]
  · rw [uIcc_of_ge h] at lip
    have k : |∫ t in b..a, K t| ≤
        ∫ t in b..a, line (|K a|+L*a) (|K a|-L*(1-a)) t := by
      apply (intervalIntegral.abs_integral_le_integral_abs h).trans
      apply intervalIntegral.integral_mono_on h (hc.abs.intervalIntegrable _ _)
        ((line_cont _ _).intervalIntegrable _ _)
      intro t ht
      have z := lip t ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at z
      unfold line
      linarith only [z]
    rw [line_int] at k
    rw [abs_of_nonpos (sub_nonpos.mpr h),intervalIntegral.integral_symm,abs_neg]
    linarith only [k]

/-- Oriented integrals cover overlapping, clipped and disjoint intervals. -/
theorem split (hc : Continuous K) (a b l r : ℝ) :
    signed K a b - signed K l r =
      2*((∫ t in b..r, K t)-(∫ t in a..l, K t)) := by
  have i := hc.intervalIntegrable (μ:=volume)
  unfold signed
  linarith only [intervalIntegral.integral_add_adjacent_intervals (i a b) (i b r),
    intervalIntegral.integral_add_adjacent_intervals (i a l) (i l r)]

theorem loss (hc : Continuous K)
    (hit : (∫ t in (0:ℝ)..1, |K t|) = signed K a b)
    (left : ∀ t ∈ uIcc a l, |K t| ≤ |K a| + L*|t-a|)
    (right : ∀ t ∈ uIcc b r, |K t| ≤ |K b| + L*|t-b|) :
    (∫ t in (0:ℝ)..1, |K t|)-signed K l r ≤
      allowance K L a l + allowance K L b r := by
  rw [hit,split hc]
  linarith only [strip hc left, strip hc right, le_abs_self (∫ t in b..r, K t),
    neg_le_abs (∫ t in a..l, K t)]

#print axioms strip
#print axioms split
#print axioms loss
end
end Periodic.ArcLoss
