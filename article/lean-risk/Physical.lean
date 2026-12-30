import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

namespace Periodic.Physical
noncomputable section
open MeasureTheory Filter
open scoped Topology

set_option maxHeartbeats 700000

/-- The two triangular contributions to the tap from a unit cell. -/
def L (p : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, (1-t)*p t
def R (p : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, t*p t

def primitive (p : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, p t

def kernel (p : ℝ → ℝ) (u v x : ℝ) :=
  primitive (primitive p) x + u + (v-u-primitive (primitive p) 1)*x

variable {p f : ℝ → ℝ} {u v : ℝ}

theorem primitive_deriv (hp : Continuous p) (x : ℝ) :
    HasDerivAt (primitive p) (p x) x :=
  intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable 0 x)
    hp.stronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt

theorem primitive_cont (hp : Continuous p) : Continuous (primitive p) :=
  continuous_iff_continuousAt.mpr fun x => (primitive_deriv hp x).continuousAt

theorem kernel_deriv (hp : Continuous p) (u v x : ℝ) :
    HasDerivAt (kernel p u v)
      (primitive p x + (v-u-primitive (primitive p) 1)) x := by
  simpa only [mul_one] using
    ((primitive_deriv (primitive_cont hp) x).add_const u).add
      ((hasDerivAt_id' x).const_mul (v-u-primitive (primitive p) 1))

theorem derivative (hp : Continuous p) (u v : ℝ) :
    deriv (kernel p u v) = fun x => primitive p x + (v-u-primitive (primitive p) 1) :=
  funext fun x => (kernel_deriv hp u v x).deriv

theorem second (hp : Continuous p) (u v : ℝ) :
    deriv (deriv (kernel p u v)) = p := by
  rw [derivative hp]
  exact funext fun x => ((primitive_deriv hp x).add_const _).deriv

theorem values (p : ℝ → ℝ) (u v : ℝ) :
    kernel p u v 0 = u ∧ kernel p u v 1 = v := by
  simp [kernel,primitive]
  ring

theorem ac (hp : Continuous p) (u v : ℝ) :
    AbsolutelyContinuousOnInterval (kernel p u v) 0 1 ∧
    AbsolutelyContinuousOnInterval (deriv (kernel p u v)) 0 1 := by
  have hc : Continuous (deriv (kernel p u v)) := by
    rw [derivative hp]
    exact (primitive_cont hp).add continuous_const
  have hc' : Continuous (deriv (deriv (kernel p u v))) := by
    rw [second hp]
    exact hp
  have hd : Differentiable ℝ (kernel p u v) := fun t =>
    (kernel_deriv hp u v t).differentiableAt
  have hd' : Differentiable ℝ (deriv (kernel p u v)) := by
    rw [derivative hp]
    exact fun t => ((primitive_deriv hp t).add_const _).differentiableAt
  exact ⟨(contDiff_one_iff_deriv.mpr ⟨hd,hc⟩).contDiffOn.absolutelyContinuousOnInterval,
    (contDiff_one_iff_deriv.mpr ⟨hd',hc'⟩).contDiffOn.absolutelyContinuousOnInterval⟩

theorem ibp (hp : Continuous p) (u v : ℝ) (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hf' : AbsolutelyContinuousOnInterval (deriv f) 0 1) :
    (∫ t in (0:ℝ)..1, f t * p t) =
      deriv (kernel p u v) 1 * f 1 - deriv (kernel p u v) 0 * f 0 -
      v * deriv f 1 + u * deriv f 0 +
      ∫ t in (0:ℝ)..1, deriv (deriv f) t * kernel p u v t := by
  obtain ⟨a,b⟩ := ac hp u v
  have h := hf.integral_mul_deriv_eq_deriv_mul b
  rw [second hp,hf'.integral_mul_deriv_eq_deriv_mul a,
      (values p u v).1,(values p u v).2] at h
  rw [h]
  ring

theorem slopes (hp : Continuous p) (u v : ℝ) :
    deriv (kernel p u v) 0 = v-u-L p ∧
    deriv (kernel p u v) 1 = v-u+R p := by
  have h1 (t : ℝ) : HasDerivAt (fun x : ℝ => 1-x) (-1) t :=
    (hasDerivAt_id' t).const_sub 1
  have h2 : (deriv fun t : ℝ => 1-t) = fun _ => (-1:ℝ) :=
    funext fun x => (h1 x).deriv
  have a : ContDiff ℝ 1 (fun t : ℝ => 1-t) :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (h1 x).differentiableAt,
      by rw [h2]; exact continuous_const⟩
  have b : ContDiff ℝ 1 (fun t : ℝ => t) := by fun_prop
  have c : ContDiff ℝ 1 (deriv fun t : ℝ => 1-t) := by
    rw [h2]
    fun_prop
  have d : ContDiff ℝ 1 (deriv fun t : ℝ => t) := by
    rw [deriv_id'']
    fun_prop
  have h := ibp hp u v a.contDiffOn.absolutelyContinuousOnInterval
    c.contDiffOn.absolutelyContinuousOnInterval
  have g := ibp hp u v b.contDiffOn.absolutelyContinuousOnInterval
    d.contDiffOn.absolutelyContinuousOnInterval
  simp [h2,deriv_id''] at h g
  unfold L R
  constructor <;> linarith

theorem peano (hp : Continuous p) (u v : ℝ) (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hf' : AbsolutelyContinuousOnInterval (deriv f) 0 1) :
    (∫ t in (0:ℝ)..1, f t * p t) =
      (L p + u - v) * f 0 + (R p + v - u) * f 1 +
      u * deriv f 0 - v * deriv f 1 +
      ∫ t in (0:ℝ)..1, deriv (deriv f) t * kernel p u v t := by
  rw [ibp hp u v hf hf',(slopes hp u v).1,(slopes hp u v).2]
  ring

theorem curvature (hp : Continuous p) (u v : ℝ)
    (hf' : AbsolutelyContinuousOnInterval (deriv f) 0 1)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, |deriv (deriv f) t| ≤ 1) :
    |∫ t in (0:ℝ)..1, deriv (deriv f) t * kernel p u v t| ≤
      ∫ t in (0:ℝ)..1, |kernel p u v t| := by
  have hc := (ac hp u v).1.continuousOn
  apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
  apply intervalIntegral.integral_mono_on zero_le_one
    (hf'.intervalIntegrable_deriv.mul_continuousOn hc).abs
    (hc.abs.intervalIntegrable)
  intro t ht
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (h t ht)

/-- Unit-cell functions indexed by the left endpoint. Coordinates are local. -/
abbrev Cells := ℕ → ℝ → ℝ
abbrev Seq := ℕ → ℝ

def incoming (P : Cells) (Q : Seq) : Seq
  | 0 => 0
  | j+1 => R (P j) + Q (j+1) - Q j

def edge (P F : Cells) (Q : Seq) (j : ℕ) :=
  incoming P Q j * F j 0 - Q j * deriv (F j) 0

def hat (P : Cells) : Seq
  | 0 => L (P 0)
  | j+1 => R (P j) + L (P (j+1))

def tap (P : Cells) (Q : Seq) (j : ℕ) :=
  hat P j + 2 * Q j - Q (j-1) - Q (j+1)

def mass (P F : Cells) (j : ℕ) :=
  ∫ t in (0:ℝ)..1, F j t * P j t

def error (P F : Cells) (Q : Seq) (j : ℕ) :=
  ∫ t in (0:ℝ)..1, deriv (deriv (F j)) t * kernel (P j) (Q j) (Q (j+1)) t

structure Record (P F : Cells) (Q : Seq) : Prop where
  origin : Q 0 = 0
  density : ∀ j, Continuous (P j)
  value : ∀ j, AbsolutelyContinuousOnInterval (F j) 0 1
  slope : ∀ j, AbsolutelyContinuousOnInterval (deriv (F j)) 0 1
  agree : ∀ j, F j 1 = F (j+1) 0
  smooth : ∀ j, deriv (F j) 1 = deriv (F (j+1)) 0

variable {P F : Cells} {Q : Seq}

theorem split_tap (h : Q 0 = 0) (P : Cells) (j : ℕ) :
    tap P Q j = incoming P Q j + (L (P j) + Q j - Q (j+1)) := by
  cases j with
  | zero => simp [tap,incoming,hat,h]
  | succ j =>
    simp only [tap,incoming,hat,Nat.succ_sub_one]
    ring

theorem difference (r : Record P F Q) (j : ℕ) :
    mass P F j = tap P Q j * F j 0 + error P F Q j + edge P F Q (j+1) - edge P F Q j := by
  unfold mass error edge
  rw [peano (r.density j) (Q j) (Q (j+1)) (r.value j) (r.slope j),r.agree,r.smooth,split_tap r.origin]
  rw [incoming]
  ring

theorem finite (r : Record P F Q) (n : ℕ) :
    (∑ j ∈ Finset.range n, mass P F j) =
      (∑ j ∈ Finset.range n, tap P Q j * F j 0) +
      (∑ j ∈ Finset.range n, error P F Q j) + edge P F Q n := by
  induction n with
  | zero => simp [edge,incoming,r.origin]
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,
        difference r n]
    ring

theorem infinite (r : Record P F Q) (h₁ : Summable (mass P F))
    (h₂ : Summable (fun j => tap P Q j * F j 0)) (h₃ : Summable (error P F Q))
    (h₄ : Tendsto (edge P F Q) atTop (𝓝 0)) :
    (∑' j, mass P F j) = (∑' j, tap P Q j * F j 0) + ∑' j, error P F Q j := by
  have h := ((h₂.hasSum.tendsto_sum_nat.add h₃.hasSum.tendsto_sum_nat).add h₄)
  rw [add_zero] at h
  apply tendsto_nhds_unique h₁.hasSum.tendsto_sum_nat
  exact h.congr (fun n => (finite r n).symm)

def cells (f : ℝ → ℝ) : Cells := fun j t => f (j+t)

theorem shift_deriv (hf : Differentiable ℝ f) (j : ℕ) (t : ℝ) :
    HasDerivAt (cells f j) (deriv f (j+t)) t := by
  simpa only [mul_one] using (hf (j+t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add (j:ℝ))

theorem lip (hf : Differentiable ℝ f) (hl : LipschitzWith 1 (deriv f)) (j : ℕ) :
    LipschitzWith 1 (deriv (cells f j)) := by
  rw [lipschitzWith_iff_dist_le_mul] at hl ⊢
  intro x y
  rw [(shift_deriv hf j x).deriv,(shift_deriv hf j y).deriv]
  simpa only [dist_add_left] using hl (j+x) (j+y)

theorem physical (hp : Continuous p) (hf : Differentiable ℝ f)
    (hl : LipschitzWith 1 (deriv f)) (hz : Q 0 = 0) :
    Record (cells p) (cells f) Q where
  origin := hz
  density j := hp.comp (continuous_const.add continuous_id)
  value j := by
    have hd : Differentiable ℝ (cells f j) := fun t => (shift_deriv hf j t).differentiableAt
    exact (contDiff_one_iff_deriv.mpr ⟨hd,(lip hf hl j).continuous⟩).contDiffOn.absolutelyContinuousOnInterval
  slope j := (lip hf hl j).lipschitzOnWith.absolutelyContinuousOnInterval
  agree j := by simp [cells]
  smooth j := by
    rw [(shift_deriv hf j 1).deriv,(shift_deriv hf (j+1) 0).deriv]
    simp

theorem error_bound (hp : Continuous p) (hf : Differentiable ℝ f)
    (hl : LipschitzWith 1 (deriv f)) (hz : Q 0 = 0) (j : ℕ) :
    |error (cells p) (cells f) Q j| ≤
      ∫ t in (0:ℝ)..1, |kernel (cells p j) (Q j) (Q (j+1)) t| := by
  have r := physical hp hf hl hz
  apply curvature (r.density j) _ _ (r.slope j)
  intro t _
  simpa only [Real.norm_eq_abs,NNReal.coe_one] using
    (norm_deriv_le_of_lipschitz (x₀ := t) (lip hf hl j))

/-- Same half-line triangular integral as the realization, expressed without
extra dependencies. -/
theorem triangular (hp : Continuous p) (j : ℕ) :
    hat (cells p) j =
      if j = 0 then ∫ t in (0:ℝ)..1, (1-t)*p t
      else ∫ t in (0:ℝ)..1, t*p ((j:ℝ)-1+t)+(1-t)*p ((j:ℝ)+t) := by
  cases j with
  | zero => simp [hat,cells,L]
  | succ j =>
    simp only [if_neg (Nat.succ_ne_zero j),hat,L,R,cells,Nat.cast_succ,add_sub_cancel_right]
    rw [intervalIntegral.integral_add]
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
    · exact Continuous.intervalIntegrable (by fun_prop) _ _

def cost (P : Cells) (Q : Seq) (j : ℕ) :=
  ∫ t in (0:ℝ)..1, |kernel (P j) (Q j) (Q (j+1)) t|

theorem chord (p : ℝ → ℝ) (u v t : ℝ) :
    kernel p u v t = kernel p 0 0 t + ((1-t)*u+t*v) := by
  unfold kernel
  ring

theorem by_height (P : Cells) (Q : Seq) (j : ℕ) :
    cost P Q j = ∫ t in (0:ℝ)..1,
      |kernel (P j) 0 0 t + ((1-t)*Q j+t*Q (j+1))| := by
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg abs (chord _ _ _ _)

/-- Half-line upper bound for actual differentiable inputs with 1-Lipschitz
derivative. The caller supplies the indicated tail and summability facts. -/
theorem bound (hp : Continuous p) (hf : Differentiable ℝ f)
    (hl : LipschitzWith 1 (deriv f)) (hz : Q 0 = 0)
    (h₁ : Summable (mass (cells p) (cells f)))
    (h₂ : Summable (fun j => tap (cells p) Q j * f j))
    (h₃ : Summable (cost (cells p) Q))
    (h₄ : Tendsto (edge (cells p) (cells f) Q) atTop (𝓝 0)) :
    |(∑' j, mass (cells p) (cells f) j) - ∑' j, tap (cells p) Q j * f j| ≤
      ∑' j, cost (cells p) Q j := by
  have hb (j : ℕ) : ‖error (cells p) (cells f) Q j‖ ≤ cost (cells p) Q j := by
    rw [Real.norm_eq_abs]
    exact error_bound hp hf hl hz j
  have he := Summable.of_norm_bounded h₃ hb
  have ht : (fun j => tap (cells p) Q j * cells f j 0) = fun j => tap (cells p) Q j * f j := by
    ext j
    simp [cells]
  have h₂' : Summable (fun j => tap (cells p) Q j * cells f j 0) := ht.symm ▸ h₂
  have hh := infinite (physical hp hf hl hz) h₁ h₂' he h₄
  rw [ht] at hh
  rw [hh,add_sub_cancel_left,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm he.norm).trans (he.norm.tsum_le_tsum hb h₃)

#print axioms primitive_deriv
#print axioms primitive_cont
#print axioms kernel_deriv
#print axioms derivative
#print axioms second
#print axioms values
#print axioms ac
#print axioms ibp
#print axioms slopes
#print axioms peano
#print axioms curvature
#print axioms split_tap
#print axioms difference
#print axioms finite
#print axioms infinite
#print axioms shift_deriv
#print axioms lip
#print axioms physical
#print axioms error_bound
#print axioms triangular
#print axioms chord
#print axioms by_height
#print axioms bound
end
end Periodic.Physical

