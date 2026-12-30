import Hat
import Curvature

namespace Periodic.Spike
noncomputable section
open Real Physical Set
set_option maxHeartbeats 2100000

def s : Finset Bool := {false,true}
def a (i : Bool) : ℝ := if i then 1000000000000/25000001000 else 1/25000001000
def l (i : Bool) : ℝ := if i then 40 else 1/1000
def p := Hat.profile s a l
def P : ℝ := 1.0001 / 25000001000

theorem mass : (∑ i ∈ s, a i/l i) = 1 := by norm_num [s,a,l]

theorem coef : ∀ i ∈ s, 0 ≤ a i := by
  intro i _
  cases i <;> norm_num [a]

theorem rates : ∀ i ∈ s, 0 < l i := by
  intro i _
  cases i <;> norm_num [l]

theorem Ppos : 0 < P := by norm_num [P]

theorem formula (x : ℝ) :
    p x = (exp (-(1/1000*x)) + 1000000000000*exp (-(40*x)))/25000001000 := by
  norm_num [p,Hat.profile,s,a,l]
  ring

theorem pos (x : ℝ) : 0 < p x := by rw [formula]; positivity

theorem cont : Continuous p := Hat.profile_cont s a l

theorem mono : Antitone p := by
  intro x y h
  rw [formula,formula]
  have e := exp_le_exp.mpr (show -(1/1000*y) ≤ -(1/1000*x) by linarith)
  have f := exp_le_exp.mpr (show -(40*y) ≤ -(40*x) by linarith)
  linarith only [e,f]

theorem fast : exp (-40) ≤ 1/10000000000000000 := by
  have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.1+1) (add_one_le_exp 0.1) 10
  rw [← exp_nat_mul,show ((10:ℕ):ℝ)*0.1 = 1 by norm_num] at q
  have y : (2.58:ℝ) ≤ exp 1 := le_trans (by norm_num) q
  have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.58) y 40
  rw [← exp_nat_mul,show ((40:ℕ):ℝ)*1 = 40 by norm_num] at z
  have e : (10000000000000000:ℝ) ≤ exp 40 := le_trans (by norm_num) z
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) e

theorem upper {x : ℝ} (h : 1 ≤ x) : p x ≤ P := by
  apply le_trans (mono h)
  rw [formula,mul_one,mul_one]
  unfold P
  linarith only [exp_le_one_iff.mpr (show -(1/1000:ℝ) ≤ 0 by norm_num),fast]

theorem lower {x : ℝ} (h : x ≤ 4) : 0.96*P ≤ p x := by
  apply le_trans _ (mono h)
  rw [formula]
  unfold P
  have e := add_one_le_exp (-(1/1000*4))
  have f : 0 < exp (-(40*4)) := exp_pos _
  norm_num at e f ⊢
  linarith

theorem core {x : ℝ} (h : x ≤ 1/80) : 400000000000*P ≤ p x := by
  rw [formula]
  unfold P
  linarith only [h,add_one_le_exp (-(40*x)),exp_pos (-(1/1000*x))]

theorem integral {T : ℝ} (hT : 1/80 ≤ T) :
    20000000*P < ∫ t in (0:ℝ)..T, t*p t := by
  let f := fun t => t*p t
  let g := fun t => t*(400000000000*P)
  have fc : Continuous f := continuous_id'.mul cont
  have gc : Continuous g := continuous_id'.mul continuous_const
  have h : ∀ t ∈ Icc (0:ℝ) (1/80), g t ≤ f t :=
    fun t ht => mul_le_mul_of_nonneg_left (core ht.2) ht.1
  have bound := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) (by norm_num : (0:ℝ) ≤ 1/80)
    (gc.intervalIntegrable _ _) (fc.intervalIntegrable _ _) h
  have h' : ∀ t ∈ Icc (1/80:ℝ) T, 0 ≤ f t :=
    fun t ht => mul_nonneg (by linarith [ht.1]) (pos t).le
  have rest := intervalIntegral.integral_nonneg (μ:=MeasureTheory.volume) hT h'
  have he := intervalIntegral.integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (fc.intervalIntegrable 0 (1/80)) (fc.intervalIntegrable (1/80) T)
  let H := fun t : ℝ => t^2*(200000000000*P)
  have deriv (x : ℝ) : HasDerivAt H (g x) x := by
    apply (((hasDerivAt_id' x).pow 2).mul_const (200000000000*P)).congr_deriv
    unfold g
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => deriv t)
    (gc.intervalIntegrable _ _)] at bound
  unfold H at bound
  change 20000000*P < ∫ t in (0:ℝ)..T, f t
  linarith only [he,bound,rest,Ppos]

theorem spike : 20000000*P < ∫ t in (0:ℝ)..(1/40), t*p t := integral (by norm_num)

theorem moment (x T : ℝ) :
    (∫ t in (0:ℝ)..T, t*p t) =
      T*deriv (kernel p 0 x) T - kernel p 0 x T := by
  let K := kernel p 0 x
  let H := fun t : ℝ => t*deriv K t-K t
  have hd (t : ℝ) : HasDerivAt K (deriv K t) t := (kernel_deriv cont 0 x t).differentiableAt.hasDerivAt
  have hd' (t : ℝ) : HasDerivAt (deriv K) (p t) t := by
    unfold K
    rw [derivative cont]
    exact (primitive_deriv cont t).add_const _
  have hh (t : ℝ) : HasDerivAt H (t*p t) t := by
    exact (((hasDerivAt_id' t).mul (hd' t)).sub (hd t)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hh t)
    ((continuous_id'.mul cont).intervalIntegrable _ _)]
  unfold H K
  rw [(values p 0 x).1]
  ring

theorem start {x : ℝ} (h : x ≤ 2*P) :
    kernel p 0 x (1-1/10000000) < 0 := by
  let T : ℝ := 1-1/10000000
  have e := integral (show 1/80 ≤ T by unfold T; norm_num)
  rw [moment x T] at e
  have f := (Curvature.support (ShapeCore.cell cont 0 x) (fun t _ => (pos t).le)
    (show 0 ≤ T by unfold T; norm_num) le_rfl (show T < 1 by unfold T; norm_num)).1
  rw [(values p 0 x).2] at f
  unfold T at e f
  linarith only [h,e,f,Ppos]

#print axioms mass
#print axioms coef
#print axioms rates
#print axioms Ppos
#print axioms formula
#print axioms pos
#print axioms cont
#print axioms mono
#print axioms fast
#print axioms upper
#print axioms lower
#print axioms core
#print axioms integral
#print axioms spike
#print axioms moment
#print axioms start
end
end Periodic.Spike
