import Hat
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Periodic.CapRate
noncomputable section
open Taper Hat
set_option maxHeartbeats 1800000

def ratio (l : ℝ) := (1 - Real.exp (-l))/l
def threshold (l : ℝ) := ratio l ^ 2

theorem ratio_pos {l : ℝ} (hl : 0 < l) : 0 < ratio l := by
  have h : Real.exp (-l) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  exact div_pos (sub_pos.mpr h) hl

theorem decreasing {x y : ℝ} (hx : 0 < x) (h : x < y) : threshold y < threshold x := by
  have hy := hx.trans h
  have he := Real.add_one_lt_exp hx.ne'
  have hr : (x+1)*Real.exp (-x) < 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr he
  have hh : (x-y+1)*Real.exp (-x) ≤ Real.exp (-y) := by
    have t := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
    rwa [← Real.exp_add,show x-y + -x = -y by ring] at t
  have hh' : ratio y < ratio x := by
    unfold ratio
    rw [div_lt_div_iff₀ hy hx]
    linarith only [mul_le_mul_of_nonneg_left hh hx.le,
      mul_lt_mul_of_pos_left hr (sub_pos.mpr h)]
  unfold threshold
  exact pow_lt_pow_left₀ hh' (ratio_pos hy).le (by decide)

theorem bracket : 3/16 < threshold 1.99541 ∧ threshold 1.99543 < 3/16 := by
  have hn : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [sq,← Real.exp_add]
    norm_num
  have h : (2.7182818283:ℝ)^2 < Real.exp 2 := by
    rw [hn]
    exact pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by decide)
  have h' : Real.exp 2 < (2.7182818286:ℝ)^2 := by
    rw [hn]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide)
  constructor
  · have e : Real.exp (-1.99541) ≤ 1/(2.7182818283^2*0.99541) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have he := mul_le_mul h.le (Real.add_one_le_exp (-0.00459)) (by norm_num) (Real.exp_pos _).le
      rw [← Real.exp_add] at he
      norm_num at he ⊢
      exact he
    have r : (1 - 1/(2.7182818283^2*0.99541))/1.99541 ≤ ratio 1.99541 :=
      div_le_div_of_nonneg_right (sub_le_sub_left e 1) (by norm_num)
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) r 2)
  · have e : 1.00457/(2.7182818286^2:ℝ) ≤ Real.exp (-1.99543) := by
      apply (div_le_iff₀ (by norm_num)).mpr
      apply le_trans _ (mul_le_mul_of_nonneg_left h'.le (Real.exp_pos _).le)
      rw [← Real.exp_add]
      simpa only [show -(1.99543:ℝ)+2 = 0.00457 by norm_num,
        show (0.00457:ℝ)+1 = 1.00457 by norm_num] using Real.add_one_le_exp 0.00457
    have r : ratio 1.99543 ≤ (1 - 1.00457/2.7182818286^2)/1.99543 :=
      div_le_div_of_nonneg_right (sub_le_sub_left e 1) (by norm_num)
    exact lt_of_le_of_lt (pow_le_pow_left₀ (ratio_pos (by norm_num)).le r 2) (by norm_num)

theorem critical : ∃ z : ℝ, 1.99541 < z ∧ z < 1.99543 ∧ threshold z = 3/16 ∧
    ∀ l : ℝ, 0 < l → (3/16 ≤ threshold l ↔ l ≤ z) := by
  have h : ContinuousOn threshold (Set.Icc 1.99541 1.99543) := by
    unfold threshold ratio
    apply ContinuousOn.pow
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx => by
      have h := hx.1
      linarith)
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc' (by norm_num : (1.99541:ℝ) ≤ 1.99543) h
    (show (3:ℝ)/16 ∈ Set.Icc _ _ from ⟨bracket.2.le,bracket.1.le⟩)
  have hl : 1.99541 < z := hz.1.lt_of_ne (fun g => by rw [← g] at e; linarith [bracket.1])
  have hu : z < 1.99543 := hz.2.lt_of_ne (fun g => by rw [g] at e; linarith [bracket.2])
  refine ⟨z,hl,hu,e,?_⟩
  intro l hpos
  rw [← e]
  rcases lt_trichotomy l z with h₁|h₁|h₁
  · exact iff_of_true (decreasing hpos h₁).le h₁.le
  · simp [h₁]
  · exact iff_of_false (not_le.mpr (decreasing (by linarith) h₁)) (not_le.mpr h₁)

#print axioms ratio_pos
#print axioms decreasing
#print axioms bracket
#print axioms critical
end
end Periodic.CapRate
