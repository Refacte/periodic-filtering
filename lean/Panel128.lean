import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory (volume)
open intervalIntegral Finset
namespace Filter128.Panel

theorem mean_distance (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, |x-(a+b)/2|) = (b-a)^2/4 := by
  let c := (a+b)/2
  have hac : a ≤ c := by unfold c; linarith
  have hcb : c ≤ b := by unfold c; linarith
  have hc : Continuous (fun x : ℝ => |x-c|) := (continuous_id.sub continuous_const).abs
  have l : (∫ x in a..c, |x-c|) = ∫ x in a..c, c-x := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le hac] at hx
    dsimp
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub]
  have r : (∫ x in c..b, |x-c|) = ∫ x in c..b, x-c := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le hcb] at hx
    exact abs_of_nonneg (sub_nonneg.mpr hx.1)
  have hid : Continuous (fun x : ℝ => x) := continuous_id
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable a c)
    (hc.intervalIntegrable c b), l, r,integral_sub intervalIntegral.intervalIntegrable_const
      (hid.intervalIntegrable a c),integral_sub (hid.intervalIntegrable c b)
      intervalIntegral.intervalIntegrable_const, integral_id,integral_id,integral_const,integral_const,
      smul_eq_mul,smul_eq_mul]
  unfold c
  ring

variable {E : Type*} [NormedAddCommGroup E]

theorem local_bound (f : ℝ → E) (a b D e : ℝ) (v : E) (hab : a ≤ b)
    (hi : IntervalIntegrable (fun x => ‖f x‖) volume a b)
    (hv : ‖f ((a+b)/2) - v‖ ≤ e)
    (hf : ∀ x ∈ Set.Ioo a b, ‖f x - f ((a+b)/2)‖ ≤ D*|x-(a+b)/2|) :
    (∫ x in a..b, ‖f x‖) ≤ (b-a)*(‖v‖+e+D*(b-a)/4) := by
  have hc : Continuous (fun x : ℝ => |x-(a+b)/2|) := (continuous_id.sub continuous_const).abs
  have hr := (hc.const_mul D).intervalIntegrable (μ := volume) a b
  calc
    _ ≤ ∫ x in a..b, (‖v‖+e) + D*|x-(a+b)/2| := by
      refine integral_mono_on_of_le_Ioo hab hi (intervalIntegral.intervalIntegrable_const.add hr) ?_
      intro x hx
      dsimp
      linarith [norm_sub_norm_le (f x) (f ((a+b)/2)),
        norm_sub_norm_le (f ((a+b)/2)) v, hf x hx]
    _ = _ := by
      rw [integral_add intervalIntegral.intervalIntegrable_const hr,integral_const,smul_eq_mul,
        integral_const_mul,mean_distance a b hab]
      ring

theorem partition (f : ℝ → E) (n : ℕ) (a D e : ℕ → ℝ) (v : ℕ → E)
    (hab : ∀ i < n, a i ≤ a (i+1))
    (hi : ∀ i < n, IntervalIntegrable (fun x => ‖f x‖) volume (a i) (a (i+1)))
    (hv : ∀ i < n, ‖f ((a i + a (i+1))/2) - v i‖ ≤ e i)
    (hf : ∀ i < n, ∀ x ∈ Set.Ioo (a i) (a (i+1)),
      ‖f x - f ((a i + a (i+1))/2)‖ ≤ D i * |x-(a i + a (i+1))/2|) :
    (∫ x in (a 0)..(a n), ‖f x‖) ≤
      ∑ i ∈ range n, (a (i+1)-a i)*(‖v i‖+e i+D i*(a (i+1)-a i)/4) := by
  rw [← sum_integral_adjacent_intervals hi]
  apply sum_le_sum
  intro i h
  have hj := mem_range.mp h
  exact local_bound f _ _ _ _ _ (hab i hj) (hi i hj) (hv i hj) (hf i hj)

theorem optimal (c : ℝ) (h : (∫ x in (0:ℝ)..1, |x-(0+1)/2|) ≤ c) :
    1/4 ≤ c := by
  rw [mean_distance 0 1 (by norm_num)] at h
  norm_num at h ⊢
  exact h

#print axioms mean_distance
#print axioms local_bound
#print axioms partition
#print axioms optimal
end Filter128.Panel
