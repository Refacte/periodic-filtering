import Mathlib.Analysis.SpecialFunctions.Log.Basic
import EvenBound
namespace Periodic.EvenScalar
noncomputable section
open Real
set_option maxHeartbeats 2400000

theorem near : exp 0.715 < 2.05 ∧ exp 0.398 < 1.49 := by
  constructor
  · refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n:=5) (by decide)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n:=5) (by decide)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

theorem anchor : 48.96 < exp 3.8915 ∧ exp 7.783 < 2400 := by
  have lo : 2.6453 < exp 0.972875 := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hi : exp 0.972875 < 2.64555 := by
    refine lt_of_le_of_lt (exp_bound' (by norm_num) (by norm_num) (n:=6) (by decide)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  constructor
  · rw [show (3.8915:ℝ)=(↑(4:ℕ):ℝ)*0.972875 by norm_num,exp_nat_mul]
    exact lt_of_lt_of_le (by norm_num : (48.96:ℝ)<2.6453^4)
      (pow_le_pow_left₀ (by norm_num) lo.le 4)
  rw [show (7.783:ℝ)=(↑(8:ℕ):ℝ)*0.972875 by norm_num,exp_nat_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le hi.le 8) (by norm_num)

theorem scale {L s : ℝ} (hs : 0 < s) (h : s^2 ≤ 16/2400)
    (rel : s^2*exp L=16) :
    7.783 ≤ L ∧ s < 0.082 ∧ L*s < 0.636 ∧ L^2*s < 5 := by
  have hL : 7.783 ≤ L := by
    apply exp_le_exp.mp
    apply anchor.2.le.trans
    apply (mul_le_mul_iff_right₀ (show 0<s^2 by positivity)).mp
    linarith
  have eq : s*exp (L/2)=4 := by
    have he : exp (L/2)*exp (L/2)=exp L := by rw [←exp_add,add_halves]
    have hh : (s*exp (L/2))^2=16 := by
      rw [mul_pow,sq (exp _),he,rel]
    nlinarith only [hh,mul_pos hs (exp_pos (L/2))]
  let z := L/2-3.8915
  have hz : 0 ≤ z := by unfold z; linarith
  have he : 1+z+z^2/2 ≤ exp z := by
    simpa [Finset.sum_range_succ, Nat.factorial] using sum_le_exp_of_nonneg hz 3
  have g := mul_le_mul anchor.1.le he (by positivity) (exp_pos _).le
  rw [←exp_add,show 3.8915+z=L/2 by unfold z;ring] at g
  have g₁ : 4*L < 0.636 * exp (L/2) := by
    unfold z at *
    nlinarith only [g,hz,sq_nonneg (L/2-3.8915)]
  have g₂ : 4*L^2 < 5*exp (L/2) := by
    unfold z at *
    nlinarith only [g,hz,sq_nonneg (L/2-3.8915)]
  refine ⟨hL,by nlinarith,?_,?_⟩
  · nlinarith only [mul_lt_mul_of_pos_left g₁ hs,eq]
  nlinarith only [mul_lt_mul_of_pos_left g₂ hs,eq]

theorem chord {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 0.082) :
    exp (-(7.78*t)) ≤ 1-(6+2/2400)*t+5*t^2 := by
  have he : 1+7.78*t+(7.78*t)^2/2+(7.78*t)^3/6 ≤ exp (7.78*t) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      sum_le_exp_of_nonneg (show 0 ≤ 7.78*t by positivity) 4
  have h₂ := mul_le_mul_of_nonneg_left h ht
  have h₃ := mul_le_mul_of_nonneg_left h₂ ht
  have h₄ := mul_le_mul_of_nonneg_left h₃ ht
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hh : 0 ≤ 1-(6+2/2400)*t+5*t^2 := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he hh)
  linarith only [ht,h₂,h₃,h₄,pow_nonneg ht 5]

#print axioms near
#print axioms anchor
#print axioms scale
#print axioms chord
end
end Periodic.EvenScalar
