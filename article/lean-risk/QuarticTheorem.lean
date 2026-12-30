import QuarticCenter
import MatchedThirtyThree
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace Periodic.QuarticTheorem
open QuarticSites QuarticRows QuarticMass QuarticLoss Real Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {v r t : ℝ} {s k J : ℕ} {a b : ℕ → ℝ}

theorem count (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hj : 20 ≤ J)
    (he : EscapeLimit.G v = t/2^J) (hs : s+k ≤ J) : ((s:ℝ)+k)*v ≤ 2 := by
  have h1 := (MatchedThirtyThree.inverse hv ht ht' (by omega) he).2
  have h0 : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have h2 : π^2 ≤ 10 := by nlinarith [pi_lt_d2,pi_pos]
  have h3 : (20:ℝ) ≤ J := by exact_mod_cast hj
  have h4 : (s:ℝ)+k ≤ J := by exact_mod_cast hs
  apply (mul_le_mul_of_nonneg_right h4 hv).trans
  apply le_of_mul_le_mul_left _ h0
  rw [lt_div_iff₀ (by positivity)] at h1
  linarith only [h1,h2,h3]

theorem convergence (hr : 0 < r) (hu : r ≤ 23/10) (hv : 0 ≤ v)
    (hk : ((s:ℝ)+k)*v ≤ 2) (ha : ∀ i, |a i| ≤ bound v (leftHeight i) s i)
    (hb : ∀ i, |b i| ≤ bound v (rightHeight r i) k i) :
    Summable a ∧ Summable b := by
  have h (n : ℕ) : (∑ i ∈ range n, (|a i|+|b i|)) ≤
      (A+2*B+M*budget)*v^4 :=
    (sum_le_sum fun i _ => add_le_add (ha i) (hb i)).trans
      (QuarticCenter.total hr hu hv hk n)
  constructor
  · apply summable_of_sum_range_norm_le (c := (A+2*B+M*budget)*v^4)
    intro n
    apply le_trans _ (h n)
    exact sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; exact le_add_of_nonneg_right (abs_nonneg _)
  · apply summable_of_sum_range_norm_le (c := (A+2*B+M*budget)*v^4)
    intro n
    apply le_trans _ (h n)
    exact sum_le_sum fun i _ => by rw [Real.norm_eq_abs]; exact le_add_of_nonneg_left (abs_nonneg _)

theorem total (hr : 0 < r) (hu : r ≤ 23/10) (hv : 0 < v)
    (hk : ((s:ℝ)+k)*v ≤ 2) (ha : ∀ i, |a i| ≤ bound v (leftHeight i) s i)
    (hb : ∀ i, |b i| ≤ bound v (rightHeight r i) k i) :
    |(∑' i, a i) + (∑' i, b i)| < 0.00014*v^4 := by
  obtain ⟨aa,bb⟩ := convergence hr hu hv.le hk ha hb
  exact QuarticCenter.central hr hu hv hk ha hb
    (aa.hasSum.add bb.hasSum).tendsto_sum_nat

/-- Conditional on the site inequalities, outer enclosure and the
    splitting identity, with the physical count bound discharged. -/
theorem residual {Y S : ℝ} (hr : 0 < r) (hu : r ≤ 23/10)
    (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hj : 20 ≤ J)
    (he : EscapeLimit.G v = t/2^J) (hs : s+k ≤ J)
    (ha : ∀ i, |a i| ≤ bound v (leftHeight i) s i)
    (hb : ∀ i, |b i| ≤ bound v (rightHeight r i) k i)
    (hS : 0.04534 < S ∧ S < 0.04957)
    (hY : Y = S*v^4+((∑' i, a i)+(∑' i, b i))) :
    0.04520 < Y/v^4 ∧ Y/v^4 < 0.04971 := by
  have hp := (MatchedHit.hit hv ht ht' (by omega) he).1
  exact QuarticCenter.combine hp (total hr hu hp (count hv ht ht' hj he hs) ha hb) hS hY

#print axioms count
#print axioms convergence
#print axioms total
#print axioms residual
end
end Periodic.QuarticTheorem

