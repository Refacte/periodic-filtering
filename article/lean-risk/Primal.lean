import ShapeCore
import ShapeInt
namespace Periodic.Primal
noncomputable section
open Frame Physical MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 1700000

variable {f p K : ℝ → ℝ}

def signal (p : ℝ → ℝ) (x y u v : ℝ) :=
  kernel (fun t => sg (kernel p x y t)) u v

theorem slopes (hf : Differentiable ℝ f) (hl : LipschitzWith 1 (deriv f)) :
    deriv f 0 = f 1 - f 0 - L (deriv (deriv f)) ∧
    deriv f 1 = f 1 - f 0 + R (deriv (deriv f)) := by
  have hd : AbsolutelyContinuousOnInterval (deriv f) 0 1 :=
    hl.lipschitzOnWith.absolutelyContinuousOnInterval
  have h₂ : (deriv fun t : ℝ => 1-t) = fun _ => (-1:ℝ) :=
    funext fun x => ((hasDerivAt_id' x).const_sub 1).deriv
  have a : ContDiff ℝ 1 (fun t : ℝ => 1-t) := by fun_prop
  have b : ContDiff ℝ 1 (fun t : ℝ => t) := by fun_prop
  have l := a.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hd
  have r := b.contDiffOn.absolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul hd
  have he : (∫ t in (0:ℝ)..1, deriv f t) = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hf t).hasDerivAt)
      (hl.continuous.intervalIntegrable _ _)
  simp [h₂,deriv_id'',he] at l r
  unfold L R
  constructor <;> linarith

theorem integral_sign (h : Continuous K) (a b : ℝ) :
    IntervalIntegrable (fun t => sg (K t)) volume a b := by
  simpa only [one_mul] using ShapeInt.integrable h (continuous_const (y:=(1:ℝ))) a b

theorem gradient (h : Continuous K) :
    LipschitzWith 1 (primitive (fun t => sg (K t))) := by
  let g := fun t => sg (K t)
  have hi := integral_sign h
  have b (x y : ℝ) (hxy : x ≤ y) : |∫ t in x..y, g t| ≤ y-x := by
    have ha : ∀ t : ℝ, |g t| = 1 := by intro t; unfold g sg; split <;> norm_num
    apply (intervalIntegral.abs_integral_le_integral_abs hxy).trans
    simp only [ha,intervalIntegral.integral_const,smul_eq_mul,mul_one,le_refl]
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,primitive]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 y) (hi y x),
      add_sub_cancel_left]
  rcases le_total y x with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    exact b y x h'
  · rw [intervalIntegral.integral_symm,abs_neg,abs_of_nonpos (sub_nonpos.mpr h'),neg_sub]
    exact b x y h'

theorem outside (h : Continuous K) {t : ℝ} (ht : K t ≠ 0) :
    ContinuousAt (fun s => sg (K s)) t := by
  rcases lt_or_gt_of_ne ht with e|e
  · apply Filter.EventuallyEq.continuousAt (y:=(-1:ℝ))
    filter_upwards [h.continuousAt.eventually_lt continuousAt_const e] with s hs
    exact if_pos hs
  · apply Filter.EventuallyEq.continuousAt (y:=(1:ℝ))
    filter_upwards [continuousAt_const.eventually_lt h.continuousAt e] with s hs
    exact if_neg hs.not_gt

theorem integral_derivative (h : Continuous K) {t : ℝ} (ht : K t ≠ 0) :
    HasDerivAt (primitive (fun s => sg (K s))) (sg (K t)) t := by
  have hm : Measurable (fun s => sg (K s)) :=
    Measurable.ite (measurableSet_lt h.measurable measurable_const) measurable_const measurable_const
  exact intervalIntegral.integral_hasDerivAt_right (integral_sign h 0 t)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (outside h ht)

theorem analytic (h : Continuous K) (u v : ℝ) :
    let g := fun t => sg (K t)
    let F := kernel g u v
    Differentiable ℝ F ∧ LipschitzWith 1 (deriv F) ∧
      ∀ t, K t ≠ 0 → deriv (deriv F) t = g t := by
  let g := fun t => sg (K t)
  let F := kernel g u v
  let c := v-u-primitive (primitive g) 1
  have hg : LipschitzWith 1 (primitive g) := gradient h
  have d (x : ℝ) : HasDerivAt F (primitive g x + c) x := by
    simpa only [mul_one] using ((primitive_deriv hg.continuous x).add_const u).add
      ((hasDerivAt_id' x).const_mul c)
  have he : deriv F = fun x => primitive g x + c := funext fun x => (d x).deriv
  refine ⟨fun x => (d x).differentiableAt,?_,?_⟩
  · change LipschitzWith 1 (deriv F)
    rw [he,lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_add_right]
    exact (lipschitzWith_iff_dist_le_mul.mp hg x y)
  · intro t ht
    change deriv (deriv F) t = _
    rw [he]
    exact ((integral_derivative h ht).add_const c).deriv

theorem piece (hp : Continuous p) (hp' : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    (x y u v : ℝ) :
    let f := signal p x y u v
    Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧ f 0 = u ∧ f 1 = v ∧
      deriv f 0 = v-u-left p x y ∧ deriv f 1 = v-u+right p x y ∧
      (∀ᵐ t : ℝ ∂volume.restrict (Ioc (0:ℝ) 1),
        deriv (deriv f) t = sg (kernel p x y t)) := by
  let f := signal p x y u v
  let g := fun t => sg (kernel p x y t)
  obtain ⟨hd,hl,hg⟩ := analytic (ShapeCore.cell hp x y).cont u v
  have ha : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0:ℝ) 1), deriv (deriv f) t = g t := by
    filter_upwards [ShapeCore.nonzero hp hp' x y] with t ht
    exact hg t ht
  have eq (w : ℝ → ℝ) :
      (∫ t in (0:ℝ)..1, w t * deriv (deriv f) t) = ∫ t in (0:ℝ)..1, w t * g t := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ha] with t ht
    rw [ht]
  have hs := slopes (f:=f) hd hl
  have hv : f 0 = u ∧ f 1 = v := values g u v
  have hL : L (deriv (deriv f)) = left p x y := eq (fun t => 1-t)
  have hR : R (deriv (deriv f)) = right p x y := eq (fun t => t)
  rw [hv.1,hv.2,hL,hR] at hs
  exact ⟨hd,hl,hv.1,hv.2,hs.1,hs.2,ha⟩

#print axioms slopes
#print axioms integral_sign
#print axioms gradient
#print axioms outside
#print axioms integral_derivative
#print axioms analytic
#print axioms piece
end
end Periodic.Primal
