import Frame
namespace Periodic.ShapeInt
noncomputable section
open Frame Physical MeasureTheory Set
set_option maxHeartbeats 1200000
variable {K w : ℝ → ℝ} {a b : ℝ}

theorem integrable (h : Continuous K) (hw : Continuous w) (a b : ℝ) :
    IntervalIntegrable (fun t => w t * sg (K t)) volume a b := by
  have hm : Measurable (fun t => sg (K t)) :=
    Measurable.ite (measurableSet_lt h.measurable measurable_const) measurable_const measurable_const
  refine (hw.intervalIntegrable a b).mono_fun
    (hw.measurable.mul hm).aestronglyMeasurable ?_
  filter_upwards with t
  simp only [Real.norm_eq_abs,abs_mul,sg]
  split <;> simp

theorem box (h : Continuous K) (hw : Continuous w)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t)
    (he : (∫ t in (0:ℝ)..1, w t) = 1/2) :
    -1/2 ≤ (∫ t in (0:ℝ)..1, w t * sg (K t)) ∧
    (∫ t in (0:ℝ)..1, w t * sg (K t)) ≤ 1/2 := by
  have hi := integrable h hw 0 1
  constructor
  · rw [neg_div,← he,← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_mono_on zero_le_one (hw.neg.intervalIntegrable _ _) hi
    intro t ht
    unfold sg
    split <;> linarith [hp t ht]
  · rw [← he]
    apply intervalIntegral.integral_mono_on zero_le_one hi (hw.intervalIntegrable _ _)
    intro t ht
    unfold sg
    split <;> linarith [hp t ht]

theorem strict (h : Continuous K) (hw : Continuous w)
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t)
    (he : (∫ t in (0:ℝ)..1, w t) = 1/2)
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hx' : 0 < w x) (hk : 0 < K x) :
    -1/2 < ∫ t in (0:ℝ)..1, w t * sg (K t) := by
  let g := fun t => w t * (min 1 (max 0 (K t)) - 1)
  have hg : Continuous g := hw.mul ((continuous_const.min (continuous_const.max h)).sub continuous_const)
  rw [neg_div,← he,← intervalIntegral.integral_neg]
  apply lt_of_lt_of_le _ (intervalIntegral.integral_mono_on zero_le_one
    (hg.intervalIntegrable _ _) (integrable h hw _ _) ?_)
  · apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hw.neg.continuousOn hg.continuousOn
    · intro t ht
      change -w t ≤ w t * (min 1 (max 0 (K t)) - 1)
      have hh : (0:ℝ) ≤ min 1 (max 0 (K t)) := le_min zero_le_one (le_max_left _ _)
      linarith only [mul_nonneg (hp t (Ioc_subset_Icc_self ht)) hh]
    · refine ⟨x,hx,?_⟩
      change -w x < w x * (min 1 (max 0 (K x)) - 1)
      have hh : (0:ℝ) < min 1 (max 0 (K x)) := lt_min zero_lt_one (hk.trans_le (le_max_right _ _))
      linarith only [mul_pos hx' hh]
  · intro t ht
    apply mul_le_mul_of_nonneg_left _ (hp t ht)
    unfold sg
    split
    · rename_i hh
      rw [max_eq_left hh.le,min_eq_right zero_le_one]
      norm_num
    · linarith only [min_le_left (1:ℝ) (max 0 (K t))]

theorem constant (hab : a ≤ b) (c : ℝ)
    (hs : ∀ t ∈ Ioo a b, sg (K t) = c) (u v : ℝ) :
    (∫ t in a..b, Local.line u v t * sg (K t)) =
      ((b-a)*u+(b^2-a^2)/2*(v-u))*c := by
  rw [← Local.line_int,← intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo (fun t ht => by rw [hs t ht])

theorem switch (h : Continuous K) (ha : a ∈ Ioo (0:ℝ) 1) (c d : ℝ)
    (hs : ∀ t ∈ Ioo 0 a, sg (K t) = c) (ht : ∀ t ∈ Ioo a 1, sg (K t) = d) (u v : ℝ) :
    (∫ t in (0:ℝ)..1, Local.line u v t * sg (K t)) =
      (a*u + a^2/2*(v-u))*c + ((1-a)*u+(1-a^2)/2*(v-u))*d := by
  have hi := integrable h (Local.line_cont u v)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a 1),
    constant ha.1.le c hs u v,constant ha.2.le d ht u v]
  ring

theorem one : Local.line 1 0 = fun t => 1-t := by ext; simp [Local.line]
theorem two : Local.line 0 1 = fun t => t := by ext; simp [Local.line]

theorem weights :
    (∫ t in (0:ℝ)..1, 1-t) = 1/2 ∧ (∫ t in (0:ℝ)..1, t) = 1/2 := by
  constructor
  · rw [← one,Local.line_int]; norm_num
  · rw [← two,Local.line_int]; norm_num

#print axioms integrable
#print axioms box
#print axioms strict
#print axioms constant
#print axioms switch
#print axioms one
#print axioms two
#print axioms weights
end
end Periodic.ShapeInt
