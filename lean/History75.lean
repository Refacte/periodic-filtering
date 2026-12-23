import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter75.History
open Real Finset
set_option maxHeartbeats 660000

theorem slope_cost {B s a b : ℝ} (hB : 0 ≤ B) (hs : 0 < s) (hb : b ≤ 0) :
    max 0 (-(B/s-a)) ≤ max 0 (-(b-a)) := by
  have hu : 0 ≤ B/s := div_nonneg hB hs.le
  exact max_le_max le_rfl (by linarith)

theorem taper_charge {B s a : ℝ} (hB : 0 ≤ B) (hs : 0 < s) :
    max 0 (-(a-B/s))-max 0 (-a) ≤ B/s := by
  rw [sub_le_iff_le_add]
  apply max_le
  · exact add_nonneg (div_nonneg hB hs.le) (le_max_left _ _)
  · linarith [le_max_right (0:ℝ) (-a)]

theorem shift_up {u v h : ℝ} (hv : 0 ≤ v) :
    v + h*v*u ≤ v*exp (h*u) := by
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (h*u)) hv]

theorem slow {l I c : ℝ} (hl : 0 ≤ l) (hu : l ≤ 1/2) (hc : 3/4 ≤ c)
    (h : 1-l^2 ≤ I ∨ 1-l/4-l^2/2 ≤ I) :
    exp (-(c*l)) ≤ I := by
  have hh : 1-l/2 ≤ I := by rcases h with h|h <;> nlinarith
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  have ha : 1+3*l/4 ≤ exp (c*l) := by nlinarith [add_one_le_exp (c*l)]
  nlinarith [mul_le_mul_of_nonneg_right ha (show 0 ≤ 1-l/2 by linarith),
    mul_le_mul_of_nonneg_left hh (exp_pos (c*l)).le]

theorem fast_decay {l : ℝ} (hl : 1/2 ≤ l) : exp (-l) ≤ 61/100 := by
  rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  have ha : (65:ℝ)/64 ≤ exp (1/64) := by linarith [add_one_le_exp ((1:ℝ)/64)]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 65/64) ha 32
  rw [← exp_nat_mul] at he
  have ht : ((65:ℝ)/64)^32 ≤ exp l := he.trans (exp_le_exp.mpr (by norm_num; linarith))
  linarith only [ht]

theorem fast {l I c : ℝ} (hl : 1/2 ≤ l)
    (h : 2*exp (-(c*l)) / (1+exp (-l)+exp (-l)^2) ≤ I) :
    exp (-(c*l)) ≤ I := by
  have he := fast_decay hl
  have hpos := exp_pos (-l)
  have hu : 1+exp (-l)+exp (-l)^2 ≤ 2 := by nlinarith
  apply le_trans _ h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu (exp_pos (-(c*l))).le]

theorem bank {ι : Type*} (s : Finset ι) (v l I : ι → ℝ)
    {c : ℝ} (hc : 3/4 ≤ c)
    (hv : ∀ i ∈ s, 0 ≤ v i) (hl : ∀ i ∈ s, 0 ≤ l i)
    (hs : ∀ i ∈ s, l i ≤ 1/2 → 1-l i^2 ≤ I i ∨ 1-l i/4-l i^2/2 ≤ I i)
    (hf : ∀ i ∈ s, 1/2 ≤ l i →
      2*exp (-(c*l i)) / (1+exp (-l i)+exp (-l i)^2) ≤ I i) :
    (∑ i ∈ s, v i*exp (-(c*l i))) ≤ ∑ i ∈ s, v i*I i := by
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hv i hi)
  rcases le_total (l i) (1/2) with h|h
  · exact slow (hl i hi) h hc (hs i hi h)
  · exact fast h (hf i hi h)

theorem strict_gap {c I t m g v r : ℝ} (hI : 0 ≤ I)
    (ht : 0 < t) (hm : t ≤ m)
    (hs : -1-c ≤ v) (hend : -c+3*v+9/2-3*I ≤ g) (hg : g ≤ 0)
    (hr : t*c+m*I ≤ r) :
    3*t/8 ≤ r := by
  have ha : 3/8 ≤ c+I := by linarith
  linarith [mul_le_mul_of_nonneg_left ha ht.le, mul_le_mul_of_nonneg_right hm hI]

theorem precision {u r E : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (he : 0 < E) (hr : r*(1+u/5) ≤ E+E*u/128) :
    r+4*(E*u/128) < E := by
  have ha := mul_le_mul_of_nonneg_left hu' (mul_pos he hu).le
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_right h hu.le, mul_pos he hu]

theorem one_period {x y D : ℝ} (hD : D ≤ 1)
    (h : y ≤ x+6/5) : y+1/5 ≤ (x+3)-(D+1/2+1/20) := by linarith

theorem six {S e r : ℝ} (hr : 0 ≤ r) (hm : r ≤ 1/80) (hS : 0 ≤ S)
    (he : e ≤ 6*S)
    (h : ∀ t : ℝ, 0 < t → t ≤ 3/25 → 2*t*S-t^2*(54/100+4*S) ≤ r) :
    e ≤ 6*Real.sqrt r := by
  have hs := Real.sqrt_nonneg r
  have hh := Real.sq_sqrt hr
  have hu : Real.sqrt r ≤ 9/80 := by nlinarith
  rcases hr.eq_or_lt with z|pos
  · rw [← z, Real.sqrt_zero, mul_zero]
    by_cases H : 0 < S
    · let t := S/(1+10*S)
      have hden : 0 < 1+10*S := by linarith
      have ht : 0 < t := by unfold t; positivity
      have hmax : t ≤ 3/25 := by unfold t; rw [div_le_iff₀ hden]; linarith
      have hyp := h t ht hmax
      have hmul : t*(1+10*S)=S := div_mul_cancel₀ _ hden.ne'
      have hc : t*(54/100+4*S) < 2*S := by nlinarith
      nlinarith [mul_lt_mul_of_pos_left hc ht]
    · linarith
  have hp := Real.sqrt_pos.mpr pos
  have hw := h (Real.sqrt r) hp (by linarith)
  have hc : 2*S - Real.sqrt r*(54/100+4*S) ≤ Real.sqrt r := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hu hS]

#print axioms slope_cost
#print axioms taper_charge
#print axioms shift_up
#print axioms slow
#print axioms fast_decay
#print axioms fast
#print axioms bank
#print axioms strict_gap
#print axioms precision
#print axioms one_period
#print axioms six
end Filter75.History
