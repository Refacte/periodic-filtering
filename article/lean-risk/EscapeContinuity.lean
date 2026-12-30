import EscapeLimit
namespace Periodic.EscapeContinuity
noncomputable section
open Filter Set Real Periodic.EscapeOrbit Periodic.EscapeLimit
open scoped Topology
set_option maxHeartbeats 1000000
variable {z t : ℝ} {k : ℕ}

theorem err_ratio (hz : 0 ≤ z) (hk : 0 < k) :
    (1+z)/(yval z k)^2 ≤ 4 := by
  have hp := ypos hz hk
  rw [div_le_iff₀ (by positivity : 0 < (yval z k)^2)]
  nlinarith [pow_le_pow_left₀ (by positivity) (first z hk) 2]

theorem uniform_error (hz : 0 ≤ z) (hk : 0 < k) :
    dist (G z) (scaled z k) ≤ log 5 / 2^k := by
  obtain ⟨a,b⟩ := bracket hz hk
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr a)]
  apply sub_le_iff_le_add'.mpr
  exact b.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (log_le_log (by positivity) (by linarith [err_ratio hz hk])) (by positivity)))

theorem uniform :
    TendstoUniformlyOn (fun k z => scaled z k) G atTop (Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop (log 5)
  filter_upwards [eventually_gt_atTop (0 : ℕ), h.eventually (gt_mem_nhds hε)] with n hn he
  intro v hv
  exact lt_of_le_of_lt (uniform_error hv hn) he

theorem ycontinuous (k : ℕ) : Continuous (fun z => yval z k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    change Continuous (fun z => (1+z+(yval z k)^2)/2)
    exact ((continuous_const.add continuous_id).add (ih.pow 2)).div_const 2

theorem continuity : ContinuousOn G (Ici 0) := by
  apply uniform.continuousOn
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (((ycontinuous n).div_const 2).continuousOn.log
    (fun x hx => (div_pos (ypos hx hn) (by norm_num : (0:ℝ) < 2)).ne')).div_const _

theorem nonneg (hz : 0 ≤ z) : 0 ≤ G z := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop
    (log ((1+z)/2))
  apply le_of_tendsto_of_tendsto h (tends hz)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (first z hn)) (by positivity)

theorem zero_orbit (k : ℕ) : yval 0 k ≤ 1 := by
  induction k with
  | zero => simp [yval]
  | succ k ih =>
    rw [yval, f]
    nlinarith [pow_le_pow_left₀ (positive le_rfl k).1 ih 2]

theorem zero : G 0 = 0 := by
  apply le_antisymm _ (nonneg le_rfl)
  apply le_of_tendsto (tends le_rfl)
  filter_upwards with n
  exact div_nonpos_of_nonpos_of_nonneg
    (log_nonpos (positive le_rfl n).1 (zero_orbit n)) (by positivity)

theorem pos (hz : 0 < z) : 0 < G z := by
  obtain ⟨k,hk⟩ := hit hz
  have h : 0 < k := Nat.pos_of_ne_zero (by
    intro e
    subst k
    norm_num [yval] at hk)
  apply lt_of_lt_of_le _ (bracket hz.le h).1
  exact div_pos (log_pos (by linarith)) (by positivity)

theorem high (t : ℝ) : t ≤ G (4*exp (2*t)) := by
  apply le_trans _ (bracket (by positivity : 0 ≤ 4*exp (2*t)) (by decide : 0 < 1)).1
  unfold scaled
  rw [pow_one, le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  calc
    t * 2 = log (exp (2*t)) := by rw [log_exp, mul_comm]
    _ ≤ _ := log_le_log (exp_pos _) (by linarith [first (4*exp (2*t)) (by decide : 0 < 1)])

theorem onto (ht : 0 ≤ t) : ∃ z, 0 ≤ z ∧ G z = t := by
  have h : 0 ≤ 4*exp (2*t) := by positivity
  have hi := intermediate_value_Icc h (continuity.mono Icc_subset_Ici_self)
  obtain ⟨z,hz,he⟩ := hi (show t ∈ Icc _ _ from ⟨zero.symm ▸ ht, high t⟩)
  exact ⟨z,hz.1,he⟩

#print axioms err_ratio
#print axioms uniform_error
#print axioms uniform
#print axioms ycontinuous
#print axioms continuity
#print axioms nonneg
#print axioms zero_orbit
#print axioms zero
#print axioms pos
#print axioms high
#print axioms onto
end
end Periodic.EscapeContinuity
