import Anchor
namespace Periodic.ShiftTrunc
noncomputable section
open Filter Horizon Model Grid Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 1800000
variable {B : ℝ} {p f : ℝ → ℝ} {u : ℕ → ℝ → ℝ} {N : ℕ → ℕ}

/-- The first two samples bound both initial conditions. -/
theorem anchors (hd : Differentiable ℝ f) (hl : LipschitzWith 1 (deriv f))
    {y : Path} {A : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hs : ∀ i : ℕ, i ≤ m → y i - 2*A ≤ f i ∧ f i ≤ y i) :
    |f 0| ≤ |y 0|+|y 1|+4*|A|+1 ∧ |deriv f 0| ≤ |y 0|+|y 1|+4*|A|+1 := by
  have z := hs 0 (by omega)
  have o := hs 1 hm
  have r := abs_le.mp (Anchor.remainder hd hl (show (0:ℝ) ≤ 1 from zero_le_one))
  norm_num at z o r
  constructor <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (y 0),neg_le_abs (y 0),le_abs_self (y 1),neg_le_abs (y 1),
      le_abs_self A,abs_nonneg A,abs_nonneg (y 1)]

theorem integrals (hp : Anchor.Normal p)
    (hd : ∀ n, Differentiable ℝ (u n))
    (hl : ∀ n, LipschitzWith 1 (deriv (u n)))
    (hb : ∀ n, |u n 0| ≤ B ∧ |deriv (u n) 0| ≤ B)
    (hN : Tendsto N atTop atTop)
    (ht : ∀ t, Tendsto (fun n => u n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ x in (0:ℝ)..(N n:ℝ), u n x * p x) atTop (𝓝 (target p f)) := by
  let g := fun n : ℕ => (Iic (N n : ℝ)).indicator (fun t : ℝ => u n t * p t)
  have hi : IntegrableOn (fun t => (2*B+1)*((1+t^2)*p t)) (Ioi (0:ℝ)) := by
    have z := (hp.toDensity.finite.add (Anchor.integrable hp).2).const_mul (2*B+1)
    simpa only [add_mul,one_mul,Pi.add_def] using z
  have meas : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioi 0)) :=
    fun n => ((hd n).continuous.mul hp.cont).aestronglyMeasurable.indicator measurableSet_Iic
  have hg : ∀ n, ∀ᵐ x ∂volume.restrict (Ioi 0), ‖g n x‖ ≤ (2*B+1)*((1+x^2)*p x) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have a := hp.pos x hx
    have b : 0 ≤ B := (abs_nonneg _).trans (hb n).1
    by_cases h : x ≤ N n
    · unfold g
      rw [indicator_of_mem (mem_Iic.mpr h),Real.norm_eq_abs,abs_mul,abs_of_pos a,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ a.le
      exact (Growth.polynomial (hd n) (hl n) (mem_Ioi.mp hx).le).trans
        (mul_le_mul_of_nonneg_right (by linarith [(hb n).1,(hb n).2]) (by positivity))
    · unfold g
      rw [indicator_of_notMem (show x ∉ Iic (N n:ℝ) from h),norm_zero]
      positivity
  have hw : ∀ᵐ x ∂volume.restrict (Ioi 0), Tendsto (fun n => g n x) atTop (𝓝 (f x*p x)) := by
    refine Eventually.of_forall fun x => ?_
    have q : Tendsto (fun n => (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
    refine ((ht x).mul_const (p x)).congr' ?_
    filter_upwards [q.eventually (eventually_ge_atTop x)] with n hn
    exact (indicator_of_mem (mem_Iic.mpr hn) (fun t => u n t * p t)).symm
  have hz := tendsto_integral_of_dominated_convergence _ meas hi hg hw
  refine hz.congr' (Eventually.of_forall fun n => ?_)
  unfold g
  rw [setIntegral_indicator measurableSet_Iic]
  exact (intervalIntegral.integral_of_le (f:=fun x : ℝ => u n x*p x) (μ:=volume)
    (Nat.cast_nonneg (N n))).symm
#print axioms anchors
#print axioms integrals
end
end Periodic.ShiftTrunc