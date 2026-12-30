import TaperMoment

namespace Periodic.TaperLoss
noncomputable section
open Physical Set MeasureTheory
set_option maxHeartbeats 2300000
variable {p : ℝ → ℝ} {x y q t : ℝ}

/-- The weighted loss on the common portion of the first cell to the right of t. -/
def strip (p : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ u in (0.31:ℝ)..1, (1-u)*(1-p u/q)

theorem primitive_repr (hp : Continuous p) (t : ℝ) :
    (∫ u in (0:ℝ)..t, (t-u)*p u) = primitive (primitive p) t := by
  have hd (u : ℝ) : HasDerivAt
      (fun w => primitive (primitive p) w + (t-w)*primitive p w) ((t-u)*p u) u := by
    refine ((primitive_deriv (primitive_cont hp) u).add
      (((hasDerivAt_id' u).const_sub t).mul (primitive_deriv hp u))).congr_deriv ?_
    ring
  have hc : Continuous (fun u : ℝ => (t-u)*p u) :=
    (continuous_const.sub continuous_id').mul hp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable _ _)]
  simp [primitive]

theorem gap (hp : Continuous p) (q t : ℝ) :
    (∫ u in (0:ℝ)..t, (t-u)*(q-p u)) = q*t^2/2 - primitive (primitive p) t := by
  have hw : Continuous (fun u : ℝ => t-u) := continuous_const.sub continuous_id'
  have hc : Continuous (fun u : ℝ => (t-u)*p u) := hw.mul hp
  have he : (fun u : ℝ => t-u) = Local.line t (t-1) := by
    ext u
    unfold Local.line
    ring
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub ((hw.intervalIntegrable _ _).mul_const q)
    (hc.intervalIntegrable _ _),primitive_repr hp,intervalIntegral.integral_mul_const,
    he,Local.line_int]
  ring

theorem nonneg (hp : Continuous p) (hq : 0 < q)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, p t ≤ q) : 0 ≤ strip p q := by
  have hc : Continuous (fun u : ℝ => (1-u)*(1-p u/q)) := by fun_prop
  have a : (∫ _u in (0.31:ℝ)..1, (0:ℝ)) = 0 := by simp
  rw [← a,strip]
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) intervalIntegrable_const
    (hc.intervalIntegrable _ _)
  intro t ht
  apply mul_nonneg (sub_nonneg.mpr ht.2.le)
  apply sub_nonneg.mpr
  exact (div_le_one hq).mpr (hu t ⟨by linarith [ht.1],ht.2⟩)

theorem compare (hp : Continuous p) (hq : 0 < q)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, p t ≤ q) (ht : 0 < t) (ht' : t < 0.31) :
    q*t^2/2 - primitive (primitive p) t ≤ t*(q/2-L p-q*strip p q) := by
  let w := fun u : ℝ => (1-u)*(q-p u)
  have hw : Continuous w := by unfold w; fun_prop
  have hc : Continuous (fun u : ℝ => (t-u)*(q-p u)) := by fun_prop
  have piece : (∫ u in (0.31:ℝ)..1, w u) = q*strip p q := by
    rw [strip,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    unfold w
    field_simp
  have full : (∫ u in (0:ℝ)..1, w u) = q/2 - L p := by
    have e := gap hp q 1
    rw [TaperMoment.first_moment hp,one_pow,mul_one] at e
    exact e
  have right : (∫ u in (0:ℝ)..0.31, w u) = q/2 - L p - q*strip p q := by
    rw [← full,← piece,← intervalIntegral.integral_add_adjacent_intervals
      (hw.intervalIntegrable 0 0.31) (hw.intervalIntegrable 0.31 1),add_sub_cancel_right]
  have e : 0 ≤ ∫ u in t..0.31, w u := by
    have z : (∫ _u in t..(0.31:ℝ), (0:ℝ)) = 0 := by simp
    rw [← z]
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht'.le intervalIntegrable_const
      (hw.intervalIntegrable _ _)
    intro u hu'
    have v : u ∈ Ioo (0:ℝ) 1 := ⟨ht.trans hu'.1,by linarith [hu'.2]⟩
    exact mul_nonneg (sub_nonneg.mpr v.2.le) (sub_nonneg.mpr (hu u v))
  have b : (∫ u in (0:ℝ)..t, (t-u)*(q-p u)) ≤ ∫ u in (0:ℝ)..t, t*w u := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le (hc.intervalIntegrable _ _)
      ((hw.intervalIntegrable _ _).const_mul t)
    intro u hu'
    unfold w
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hu u ⟨hu'.1,by linarith [hu'.2]⟩))
    nlinarith [hu'.1]
  rw [gap hp,intervalIntegral.integral_const_mul] at b
  rw [← right,← intervalIntegral.integral_add_adjacent_intervals
    (hw.intervalIntegrable 0 t) (hw.intervalIntegrable t 0.31)]
  linarith only [b,mul_nonneg ht.le e]

theorem budget (hp : Continuous p) (hq : 0 < q)
    (hu : ∀ t ∈ Ioo (0:ℝ) 1, p t ≤ q) (ht : 0 < t) (ht' : t < 0.304)
    (hx : q*0.29182/2 ≤ x) (hy : 0 ≤ y) (et : kernel p x y t = 0) :
    y/q + strip p q < 0.015 := by
  have hc := compare hp hq hu ht (by linarith)
  rw [kernel,TaperMoment.first_moment hp] at et
  have a : t*(y+q*strip p q) ≤ q*(t-0.29182)*(1-t)/2 := by
    linarith only [hc,et,mul_le_mul_of_nonneg_right hx (show 0 ≤ 1-t by linarith)]
  have b : 0.29182 ≤ t := by
    by_contra! h
    have z := mul_neg_of_neg_of_pos (sub_neg.mpr h) (show 0 < 1-t by linarith)
    have v := mul_nonneg ht.le (add_nonneg hy (mul_nonneg hq.le (nonneg hp hq hu)))
    linarith only [v,a,mul_neg_of_pos_of_neg hq z]
  have c := mul_le_mul (show t-0.29182 ≤ 0.304-0.29182 by linarith)
    (show 1-t ≤ 1-0.29182 by linarith) (show 0 ≤ 1-t by linarith) (by norm_num)
  have d : y+q*strip p q < 0.015*q := by
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [a,mul_le_mul_of_nonneg_left c hq.le,mul_le_mul_of_nonneg_left b hq.le,hq]
  rw [← lt_sub_iff_add_lt,div_lt_iff₀ hq]
  linarith only [d]

#print axioms primitive_repr
#print axioms gap
#print axioms nonneg
#print axioms compare
#print axioms budget
end
end Periodic.TaperLoss
