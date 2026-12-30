import PoleDecay
namespace Periodic.PoleWeighted
noncomputable section
open PoleSchedule PoleDecay PoleSeries Finset
set_option maxHeartbeats 2500000

variable {n i j d : ℕ} {C Y B : ℝ} {z : ℕ → ℝ}

/-- Weights with at most one unit of displacement in the exponent use
the moment sum. Faster weights use the earlier-spike decay estimate. -/
theorem uniform (hc : 1 ≤ C) (hb : 0.99 ≤ B) (hy : Y ≤ 8*C*B)
    (hs : ∀ j < n, z j ≤ 8*C*2^power j d ∨ z j ≤ rem (rate j)) :
    Y+∑ j ∈ range n, z j ≤ 9*C*(B+spikes n d) := by
  have h (j : ℕ) (h : j ∈ range n) :
      z j ≤ 8*C*2^power j d + rem (rate j) := by
    rcases hs j (mem_range.mp h) with hj|hj
    · exact hj.trans (le_add_of_nonneg_right (by unfold rem; positivity))
    · exact hj.trans (le_add_of_nonneg_left
        (mul_nonneg (by linarith only [hc]) (zpow_pos (by norm_num) _).le))
  have hh := sum_le_sum h
  rw [sum_add_distrib,← mul_sum] at hh
  have hp : 0 ≤ spikes n d := sum_nonneg fun _ _ => (zpow_pos (by norm_num) _).le
  have hu := mul_le_mul hc (show 0.99 ≤ B+spikes n d by linarith only [hp,hb])
    (by norm_num) (show 0 ≤ C by linarith only [hc])
  unfold spikes at hu ⊢
  linarith only [hh,hy,hu,PoleDecay.uniform n]

theorem far (h : i < j) (hd : d ≤ 4*i+4) :
    2*power j d ≤ -3*(rate j : ℤ) := by
  have hh : (d:ℤ)-2-4*j ≤ -2 := by omega
  have hl := mul_le_mul_of_nonneg_left hh (show (0:ℤ) ≤ rate j by omega)
  have hb := bounds j
  unfold power
  omega

theorem older (h : i < j) (hd : d ≤ 4*i+4) :
    8*(rate j:ℝ)*2^power j d ≤ rem (rate j) := by
  have hl := far h hd
  have hb := bounds j
  have hm : (2:ℝ)^power j d ≤ 2^(-(rate j:ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  rw [zpow_neg,zpow_natCast] at hm
  have hq : (2:ℝ) ≤ rate j := by exact_mod_cast (show 2 ≤ rate j by omega)
  have hh := mul_nonneg (show 0 ≤ (rate j:ℝ) by linarith only [hq]) (sub_nonneg.mpr hq)
  unfold rem
  rw [div_eq_mul_inv]
  exact mul_le_mul (by linarith only [hh]) hm (zpow_pos (by norm_num) _).le (by positivity)

theorem mass (hd : d ≤ 4*i+4) (hb : 0.99 ≤ B) (hy : Y ≤ 8*B)
    (h : ∀ j < n, z j ≤ 8*(rate j:ℝ)*2^power j d) :
    Y+∑ j ∈ range n, z j ≤ 9*(rate i:ℝ)*(B+spikes n d) := by
  have hi : (1:ℝ) ≤ rate i := by exact_mod_cast (show 1 ≤ rate i by have := bounds i; omega)
  apply uniform hi hb
  · linarith only [hy,mul_le_mul_of_nonneg_right hi (show 0 ≤ B by linarith only [hb])]
  intro j hj
  rcases le_or_gt j i with w|w
  · left
    have hm : (rate j:ℝ) ≤ rate i := by exact_mod_cast rising.monotone w
    exact (h j hj).trans (mul_le_mul_of_nonneg_right (by linarith only [hm])
      (zpow_pos (by norm_num) _).le)
  exact Or.inr ((h j hj).trans (older w hd))

#print axioms uniform
#print axioms far
#print axioms older
#print axioms mass
end
end Periodic.PoleWeighted
