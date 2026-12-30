import PoleAmplitude
import PoleDensity
namespace Periodic.PoleOutput
noncomputable section
open PoleUnit PoleSchedule PoleSeries PolePower PoleAmplitude MeasureTheory Real Finset
set_option maxHeartbeats 2800000
variable {n i d : ℕ} {s u v : ℝ}

def total (s u : ℝ) (n d : ℕ) (t : ℝ) :=
  (2:ℝ)^(u-s*t)/w s+cell n d t

theorem physical (hs : 0 ≤ s) (ht : s ≤ 0.01) (u : ℝ) (n d : ℕ) :
    (∫ t in (0:ℝ)..1, t*total s u n d t) = (2:ℝ)^u+spikes n d := by
  have hw : 0 < w s := by linarith only [(base hs ht).1]
  have hc : Continuous (fun t : ℝ => cell n d t) := by
    unfold cell
    apply continuous_finset_sum
    intro j _
    exact (continuous_const.rpow (by fun_prop)
      (fun _ => Or.inl (by norm_num : (2:ℝ) ≠ 0))).div_const _
  have h : Continuous (fun t : ℝ => (2:ℝ)^(u-s*t)) :=
    continuous_const.rpow (by fun_prop) (fun _ => Or.inl (by norm_num))
  simp only [total,mul_add]
  have a : Continuous (fun t : ℝ => t*((2:ℝ)^(u-s*t)/w s)) := continuous_id.mul (h.div_const _)
  have b : Continuous (fun t : ℝ => t*cell n d t) := continuous_id.mul hc
  rw [intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
    exactCell _ _ hw.ne',moments]

theorem fast (j d : ℕ) (v : ℝ) :
    (2:ℝ)^((power j d:ℝ) - (rate j:ℝ)*(-v))/w (rate j) ≤ PoleDensity.edge j d v := by
  have hg : (1:ℝ) ≤ rate j := by exact_mod_cast (show 1 ≤ rate j by have := bounds j; omega)
  have hp : 0 < (rate j:ℝ) := by linarith only [hg]
  rw [mul_neg,sub_neg_eq_add]
  apply (div_le_div_of_nonneg_left (by positivity) (by positivity) (lower hg)).trans
  unfold PoleDensity.edge
  rw [one_div,div_inv_eq_mul,mul_comm]
  
theorem value (hs : 0 ≤ s) (ht : s ≤ 0.01) (hu : -0.01 ≤ u) (hb : u ≤ 0)
    (hd : d ≤ 4*i+4) (hv : 0 ≤ v) (hl : (rate i:ℝ)*v ≤ 1) :
    total s u n d (-v) ≤ 9*(rate i:ℝ)^2*(∫ t in (0:ℝ)..1, t*total s u n d t) := by
  rw [physical hs ht]
  unfold total cell
  apply PoleDensity.density hd (slow hu hb).1 _ hv hl (fun j _ => fast j d v)
  have hi : (1:ℝ) ≤ rate i := by exact_mod_cast (show 1 ≤ rate i by have := bounds i; omega)
  have ht' : u-s*(-v) ≤ 1 := by
    linarith only [hb,hl,mul_le_mul_of_nonneg_right (show s ≤ (rate i:ℝ) by linarith only [ht,hi]) hv]
  have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ht'
  rw [Real.rpow_one] at h
  have hw := (base hs ht).1
  apply (div_le_iff₀ (by linarith only [hw] : (0:ℝ) < w s)).mpr
  have a := mul_le_mul (slow hu hb).1 hw.le (by norm_num) (show 0 ≤ (2:ℝ)^u by positivity)
  linarith only [a,h]

#print axioms physical
#print axioms fast
#print axioms value
end
end Periodic.PoleOutput
