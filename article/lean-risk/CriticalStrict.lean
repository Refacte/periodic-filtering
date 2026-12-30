import CriticalRate
namespace Periodic.CriticalStrict
noncomputable section
open Real Set Filter Periodic.CriticalRate
open scoped Topology
set_option maxHeartbeats 1000000
variable {v r s : ℝ}

theorem gap (hv : 0 ≤ v) (hr : 4/5 ≤ r) (hrs : r ≤ s) (n : ℕ) :
    (9/5)^n*(s-r) ≤ y v s n - y v r n := by
  induction n with
  | zero => rw [init,init]; linarith
  | succ n ih =>
    have hy : 0 ≤ y v s n - y v r n :=
      le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hrs)) ih
    have h := CriticalRate.floor hv hr n
    rw [pow_succ, CriticalRate.succ, CriticalRate.succ, f, f]
    nlinarith only [ih,mul_nonneg (show 0 ≤ y v s n + y v r n - 18/5 by linarith) hy]

/-- Separation of two starting points eventually exceeds the width of the
finite rate certificate. No derivative of the limiting function is needed. -/
theorem strict (hv : 0 ≤ v) (hv' : v ≤ 1/10) : StrictMonoOn (g v) (Ici (4/5)) := by
  intro r hr s hs hrs
  have hp := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 9/5 by norm_num)
  obtain ⟨n,hn⟩ := (hp.eventually (eventually_gt_atTop (1/(s-r)))).exists
  have he : 1 < y v s n - y v r n :=
    ((div_lt_iff₀ (sub_pos.mpr hrs)).mp hn).trans_le (gap hv hr hrs.le n)
  have hl := (bounds hv hv' hr n).2
  have hu := (bounds hv hv' hs n).1
  have ht : exp (2^n*g v r) < exp (2^n*g v s) := by linarith
  exact (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < 2^n)).mp (exp_lt_exp.mp ht)

theorem width (hv : 0 ≤ v) (hv' : v ≤ 1/10) (hr : 4/5 ≤ r) (j : ℕ) :
    dist (g v r) (scaled v r j) ≤ log 2 / 2^j := by
  obtain ⟨a,b⟩ := bracket hv hv' hr j
  have hy : 1 ≤ y v r j := by linarith [CriticalRate.floor hv hr j]
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr a)]
  apply le_trans (sub_le_sub b (le_refl (scaled v r j)))
  unfold scaled upper
  rw [← sub_div, log_div (by linarith : y v r j ≠ 0) (by norm_num)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [log_le_log (by linarith) (by linarith : (y v r j+1)/2 ≤ y v r j)]

theorem uniform (hv : 0 ≤ v) (hv' : v ≤ 1/10) :
    TendstoUniformlyOn (fun j r => scaled v r j) (g v) atTop (Ici (4/5)) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop (log 2)
  filter_upwards [h.eventually (gt_mem_nhds hε)] with j hj
  intro r hr
  exact lt_of_le_of_lt (width hv hv' hr j) hj

theorem orbit_continuous (v : ℝ) (j : ℕ) : Continuous (fun r => y v r j) := by
  induction j with
  | zero => exact continuous_const.add continuous_id
  | succ j ih =>
    simp only [CriticalRate.succ, f]
    exact (continuous_const.add (ih.pow 2)).div_const 2

theorem continuity (hv : 0 ≤ v) (hv' : v ≤ 1/10) : ContinuousOn (g v) (Ici (4/5)) := by
  apply (uniform hv hv').continuousOn
  apply Eventually.frequently
  filter_upwards with j
  apply ContinuousOn.div_const
  apply ContinuousOn.log ((orbit_continuous v j).div_const 2).continuousOn
  intro x hx
  linarith [CriticalRate.floor hv hx j]

#print axioms gap
#print axioms strict
#print axioms width
#print axioms uniform
#print axioms orbit_continuous
#print axioms continuity
end
end Periodic.CriticalStrict
