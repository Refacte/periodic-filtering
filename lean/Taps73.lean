import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Local estimates for tap accuracy with constants independent of prefix length.
The ramp lemma integrates the actual positive part on a mismatch interval.
-/
noncomputable section
namespace Filter73.Taps
set_option maxHeartbeats 1200000

/-- In local coordinates, the positive part of f is the signed mismatch.
Translate and, as necessary, reflect the gap and negate the kernel. -/
theorem ramp {f : ℝ → ℝ} {M r d : ℝ}
    (hf : Continuous f) (hM : 0 < M) (h0 : 0 ≤ f 0)
    (length : f 0 ≤ M*d)
    (lip : ∀ s ∈ Set.Icc (0:ℝ) d, |f s - f 0| ≤ M*s)
    (loss : (∫ s in (0:ℝ)..d, 2 * max (f s) 0) ≤ r) :
    (f 0)^2 ≤ M*r := by
  have h : 0 ≤ f 0/M := div_nonneg h0 hM.le
  have hu : f 0/M ≤ d := (div_le_iff₀ hM).mpr (by linarith)
  have hi : (∫ s in (0:ℝ)..(f 0/M), 2*(f 0 - M*s)) ≤ r := by
    refine le_trans ?_ loss
    have hc : Continuous (fun s => 2 * max (f s) 0) := by fun_prop
    apply le_trans _ (intervalIntegral.integral_mono_interval
      (le_refl (0:ℝ)) h hu (Filter.Eventually.of_forall
        (fun x => mul_nonneg (by norm_num) (le_max_right (f x) 0)))
      (hc.intervalIntegrable 0 d))
    apply intervalIntegral.integral_mono_on_of_le_Ioo h
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hc.intervalIntegrable _ _)
    intro t ht
    have hb := (abs_le.mp (lip t ⟨ht.1.le, ht.2.le.trans hu⟩)).1
    linarith only [hb, le_max_left (f t) 0]
  have hd (s : ℝ) :
      HasDerivAt (fun x : ℝ => 2*f 0*x-M*x^2) (2*(f 0-M*s)) s := by
    have e := hasDerivAt_id' s
    convert ((e.const_mul (2*f 0)).sub ((e.pow 2).const_mul M)) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at hi
  have eq : 2*f 0*(f 0 / M) - M*(f 0/M)^2 -
      (2*f 0*0 - M*0^2) = (f 0)^2/M := by
    field_simp
    ring
  rw [eq, div_le_iff₀ hM] at hi
  linarith

/-- The slope u of any chord of the primitive differs from its secant slope
v by at most the local mass m. w is the slope of the trial line. The residuals
on the two test knots of separation d are x and y. -/
theorem localSlope {u v w m d F x y : ℝ}
    (hd : 79/100 ≤ d) (hu : |u-v| ≤ m)
    (hw : (v-w)*d = y-x) (hx : |x| ≤ F) (hy : |y| ≤ F) :
    |u-w| ≤ m + 200/79*F := by
  have ht : |v-w| * d ≤ 2*F := by
    rw [← abs_of_nonneg (show 0 ≤ d by linarith), ← abs_mul, hw]
    linarith only [abs_sub y x, hx, hy]
  linarith only [abs_sub_le u v w, hu, ht, mul_le_mul_of_nonneg_left hd (abs_nonneg (v-w))]

/-- The triangle fits the negative interval at a positive switch error. -/
theorem positiveRoom {m F d : ℝ} (hm : 0 ≤ m) (hF : 0 ≤ F) (hd : 79/100 ≤ d) :
    F ≤ (m + 200/79*F)*d := by
  nlinarith [mul_le_mul_of_nonneg_left hd hF]

/-- At a negative switch error, the nonnegative endpoint gives enough room. -/
theorem negativeRoom {x e d M : ℝ} (hx : x ≤ 0) (he : 0 ≤ e)
    (hl : |x-e| ≤ M*d) : |x| ≤ M*d := by
  rw [abs_of_nonpos hx]
  linarith only [he,(abs_le.mp hl).1]

/-- Affine height error evaluated at the endpoints of a length-two gap.
The sum, as opposed to two separate maxima, has amplification 4/(b-a). -/
theorem extrapolation {a b x y F : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 2) (hd : 79/100 ≤ b-a)
    (hx : |x| ≤ F) (hy : |y| ≤ F) :
    |(b*x-a*y)/(b-a)| + |((2-a)*y-(2-b)*x)/(b-a)| ≤ 400/79*F := by
  have hv : 0 < b-a := by linarith
  have hu : 0 ≤ F := (abs_nonneg x).trans hx
  have h1 := abs_sub (b*x) (a*y)
  have h2 := abs_sub ((2-a)*y) ((2-b)*x)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg (show 0 ≤ b by linarith)] at h1
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hb),
      abs_of_nonneg (show 0 ≤ 2-a by linarith)] at h2
  rw [abs_div,abs_div,abs_of_pos hv, ← add_div, div_le_iff₀ hv]
  linarith only [hx,hy,h1,h2,mul_le_mul_of_nonneg_right hd hu]

#print axioms ramp
#print axioms localSlope
#print axioms positiveRoom
#print axioms negativeRoom
#print axioms extrapolation

/-- Trial line endpoint sum from local residuals at the true switches.
x and y are the signed kernel values at those switches, u and v record
the differences between the spliced and original primitives there. -/
theorem gapEndpoints {a b x y u v F Z : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 2) (hd : 79/100 ≤ b-a)
    (hx : |x| ≤ F) (hy : |y| ≤ F) (hu : |u| ≤ Z) (hv : |v| ≤ Z) :
    |(b*(u-x)-a*(v-y))/(b-a)| + |((2-a)*(v-y)-(2-b)*(u-x))/(b-a)| ≤
      400/79*(F+Z) := by
  apply extrapolation ha hb hd
  · linarith only [abs_sub u x, hu,hx]
  · linarith only [abs_sub v y, hv,hy]

open Real in
private theorem expStep : Real.exp (-3) ≤ 1/16 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<16)]
  have h1 : (13:ℝ)/5 ≤ exp 1 := by linarith [exp_one_gt_d9]
  have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 13/5) h1 3
  rw [show (3:ℝ) = 1+1+1 by norm_num, exp_add,exp_add]
  linarith only [h3]

open Real

/-- Potential used to control both switch errors beyond the splice.
Only the larger error at either of the two switches is charged. -/
def pot (s : ℝ) : ℝ := (11/10*s + 13/10)*exp (-s)

theorem potInitial : pot 1 ≤ 1 := by
  unfold pot
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith [exp_one_gt_d9]

theorem potDrop {s : ℝ} (hs : 0 ≤ s) :
    (s+1)*exp (-s) ≤ pot s - pot (s+3) := by
  unfold pot
  rw [show -(s+3) = -s + -3 by ring,exp_add]
  apply sub_nonneg.mp
  have hh := mul_le_mul_of_nonneg_left expStep
    (show 0 ≤ (11/10*(s+3)+13/10)*exp (-s) by positivity)
  linarith only [hh, mul_nonneg hs (exp_pos (-s)).le, exp_pos (-s)]

/-- For one fast pole, the left side is the primitive displacement
divided by the integrated displacement of that pole. s is the beginning
of the gap measured from the splice, t is any point farther to the right. -/
theorem splicePoint {l s t : ℝ} (hl : 1 < l) (hs : 0 ≤ s) (ht : s ≤ t) :
    (exp (-t)-exp (-(l*t)))*l/(l-1) ≤ pot s - pot (s+3) := by
  have hd := sub_pos.mpr hl
  have ht' := hs.trans ht
  have h1 : (1-exp (-((l-1)*t)))*l ≤ (t+1)*(l-1) := by
    linarith only [add_one_le_exp (-((l-1)*t)),
      mul_nonneg hd.le (exp_pos (-((l-1)*t))).le]
  apply le_trans _ (potDrop hs)
  have h2 : (t+1)*exp (-t) ≤ (s+1)*exp (-s) := by
    rw [show -s = (t-s) + -t by ring,exp_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (t-s))
      (show 0 ≤ s+1 by positivity), mul_nonneg hs (sub_nonneg.mpr ht)]
  apply le_trans _ h2
  rw [div_le_iff₀ hd,show -(l*t) = -t + -((l-1)*t) by ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left h1 (exp_pos (-t)).le]

/-- Uniform finite partial sum bound, with arbitrary points t j from
gaps beginning at offsets 1,4,7,... relative to the splice. -/
theorem spliceSum {l : ℝ} (hl : 1 < l) (t : ℕ → ℝ)
    (ht : ∀ j : ℕ, 1+3*(j:ℝ) ≤ t j) (n : ℕ) :
    ∑ j ∈ Finset.range n, (exp (-t j)-exp (-(l*t j)))*l/(l-1) ≤ 1 := by
  have aux (k : ℕ) :
      (∑ j ∈ Finset.range k, (exp (-t j)-exp (-(l*t j)))*l/(l-1)) +
        pot (1+3*(k:ℝ)) ≤ 1 := by
    induction k with
    | zero => simpa using potInitial
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ,show 1+3*((k:ℝ)+1) = 1+3*k+3 by ring]
      linarith only [ih, splicePoint hl (by positivity) (ht k)]
  have hp : 0 ≤ pot (1+3*(n:ℝ)) := by unfold pot; positivity
  linarith only [hp, aux n]

#print axioms gapEndpoints
#print axioms potInitial
#print axioms potDrop
#print axioms splicePoint
#print axioms spliceSum

/-- x and y are changes of the left and right endpoint heights on long
gaps. w j is the slope change on the unit gap just before long gap j,
with w 0 = 0. Each summand counts the changes of two consecutive taps. -/
def pair (x y w : ℕ → ℝ) (j : ℕ) : ℝ :=
  |(y j-x j)/2-w j| + |w (j+1)-(y j-x j)/2|

theorem pairPartial (x y w : ℕ → ℝ)
    (hw : w 0 = 0) (ht : ∀ j, w (j+1) = x (j+1)-y j) (n : ℕ) :
    ∑ j ∈ Finset.range n, pair x y w j ≤
      3 * ∑ j ∈ Finset.range (n+1), (|x j| + |y j|) := by
  have aux (k : ℕ) :
      (∑ j ∈ Finset.range k, pair x y w j) + |w k| - 2*|x k| ≤
        3 * ∑ j ∈ Finset.range k, (|x j| + |y j|) := by
    induction k with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,hw,abs_zero]
      linarith only [abs_nonneg (x 0)]
    | succ k ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ,pair]
      have hse : |(y k-x k)/2| ≤ (|x k|+|y k|)/2 := by
        rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
        linarith only [abs_sub (y k) (x k)]
      have hbr : |w (k+1)| ≤ |x (k+1)|+|y k| := by
        rw [ht]
        exact abs_sub _ _
      linarith only [ih, hse,hbr,abs_sub ((y k-x k)/2) (w k),
        abs_sub (w (k+1)) ((y k-x k)/2)]
  rw [Finset.sum_range_succ]
  linarith only [aux n, abs_nonneg (w n), abs_nonneg (x n), abs_nonneg (y n)]

/-- Infinite tap norm bound from uniform bounds on the sums of the
endpoint errors over arbitrary finite prefixes. -/
theorem pairTotal (x y w : ℕ → ℝ)
    (hw : w 0 = 0) (ht : ∀ j, w (j+1) = x (j+1)-y j) {B : ℝ}
    (h : ∀ n, ∑ j ∈ Finset.range n, (|x j| + |y j|) ≤ B) :
    Summable (pair x y w) ∧ (∑' j, pair x y w j) ≤ 3*B := by
  have hn (j : ℕ) : 0 ≤ pair x y w j := by unfold pair; positivity
  have hu (n : ℕ) : ∑ j ∈ Finset.range n, pair x y w j ≤ 3*B :=
    (pairPartial x y w hw ht n).trans (mul_le_mul_of_nonneg_left (h (n+1)) (by norm_num))
  exact ⟨summable_of_sum_range_le hn hu, Real.tsum_le_of_sum_range_le hn hu⟩

#print axioms pairPartial
#print axioms pairTotal

/-- The same normalized error estimate holds for a rate cap c anywhere
from 1 up to 1.1, including the critical rate divided by three. -/
theorem spliceScaled {l c : ℝ} (hl : c < l) (hc : 1 ≤ c) (hc' : c ≤ 11/10)
    (t : ℕ → ℝ) (ht : ∀ j : ℕ, 1+3*(j:ℝ) ≤ t j) (n : ℕ) :
    ∑ j ∈ Finset.range n, (exp (-(c*t j))-exp (-(l*t j)))*c*l/(l-c) ≤ 1 := by
  have hcp : 0 < c := by linarith
  have hd : 0 < l-c := by linarith
  have hlt : 1 < l/c := (lt_div_iff₀ hcp).mpr (by linarith)
  have hi : c * pot 1 ≤ 1 := by
    unfold pot
    rw [exp_neg,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have aux (k : ℕ) :
      (∑ j ∈ Finset.range k, (exp (-(c*t j))-exp (-(l*t j)))*c*l/(l-c)) +
        c * pot (1+3*(k:ℝ)) ≤ 1 := by
    induction k with
    | zero => simpa using hi
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ,show 1+3*((k:ℝ)+1) = 1+3*k+3 by ring]
      have ht' : 1+3*(k:ℝ) ≤ c*t k := by
        have hk := ht k
        nlinarith [mul_nonneg (sub_nonneg.mpr hc)
          ((show (0:ℝ) ≤ 1+3*k by positivity).trans hk)]
      have hp := mul_le_mul_of_nonneg_left (splicePoint hlt (by positivity) ht') hcp.le
      have hr : l/c * (c*t k) = l*t k := by field_simp
      rw [hr] at hp
      have he : (exp (-(c*t k))-exp (-(l*t k)))*c*l/(l-c) =
          c*((exp (-(c*t k))-exp (-(l*t k)))*(l/c)/(l/c-1)) := by
        have hq := sub_pos.mpr hlt
        field_simp
      rw [he]
      linarith only [ih,hp]
  have hp : 0 ≤ c * pot (1+3*(n:ℝ)) := by unfold pot; positivity
  linarith only [hp, aux n]

#print axioms spliceScaled
end Filter73.Taps
