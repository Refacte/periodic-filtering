import EscapeLimit
import Mathlib.Data.Nat.Choose.Bounds
namespace Periodic.CriticalDegree
open Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {p : ℕ → ℝ} {i m n : ℕ}

def source (n : ℕ) : ℝ := (-1:ℝ)^(n+1) * n / ((n+1:ℝ)*2^(n+1))

def term (p : ℕ → ℝ) (n i : ℕ) : ℝ :=
  p i * (i.choose (n+1-i) : ℝ) * (1/2:ℝ)^(n+1-i)

/-- The redundant lower indices in the sum have zero binomial factors. -/
structure Recurrence (p : ℕ → ℝ) (m : ℕ) : Prop where
  zero : p 0 = 0
  step : ∀ n, 1 ≤ n → n ≤ m →
    p n = 2/n * (source n - ∑ i ∈ range n, term p n i)

theorem choose_bound (h : i < n) :
    (i.factorial:ℝ) * (i.choose (n+1-i) : ℝ) ≤ n.factorial * (n:ℝ) / 2 := by
  have hp : 2 ≤ n+1-i := by omega
  have hf : (2:ℝ) ≤ (n+1-i).factorial := by
    exact_mod_cast (show 2 ≤ (n+1-i).factorial from Nat.factorial_le hp)
  have hc : (i.choose (n+1-i) : ℝ) ≤ (i:ℝ)^(n+1-i)/2 :=
    (Nat.choose_le_pow_div _ _).trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hf)
  have he : (i.factorial:ℝ) * (i:ℝ)^(n-i) ≤ n.factorial := by
    exact_mod_cast Nat.factorial_mul_pow_sub_le_factorial h.le
  apply le_trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  rw [show n+1-i = n-i+1 by omega, pow_succ, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right
    (mul_le_mul he (by exact_mod_cast h.le) (by positivity) (by positivity)) (by norm_num)

theorem dyadic (n : ℕ) : (∑ i ∈ range n, (1/2:ℝ)^(n+1-i)) ≤ 1/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have he : (∑ i ∈ range n, (1/2:ℝ)^(n+1+1-i)) =
        (∑ i ∈ range n, (1/2:ℝ)^(n+1-i)) * (1/2) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show n+1+1-i = (n+1-i)+1 by omega, pow_succ]
    rw [he, show n+1+1-n = 2 by omega]
    linarith

theorem forcing (hn : 1 ≤ n) : |source n| ≤ (n.factorial:ℝ) * n / 8 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (4:ℝ) ≤ 2^(n+1) := by
    exact le_trans (by norm_num : (4:ℝ) ≤ 2^2)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have h3 : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  unfold source
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity)]
  apply le_trans (b := (n:ℝ)/8)
  · exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  · exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) h3) (by norm_num)

theorem convolution (hp : ∀ i < n, |p i| ≤ (i.factorial:ℝ)/2) :
    |∑ i ∈ range n, term p n i| ≤ (n.factorial:ℝ) * n / 8 := by
  let c : ℝ := n.factorial * (n:ℝ)/4
  calc
    _ ≤ ∑ i ∈ range n, |term p n i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range n, c * (1/2:ℝ)^(n+1-i) := by
      apply sum_le_sum
      intro i hi
      have hl := mem_range.mp hi
      unfold term
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (i.choose (n+1-i))),
        abs_of_pos (by positivity : 0 < (1/2:ℝ)^(n+1-i))]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold c
      linarith only [choose_bound hl,
        mul_le_mul_of_nonneg_right (hp i hl) (Nat.cast_nonneg (α := ℝ) (i.choose (n+1-i)))]
    _ = c * (∑ i ∈ range n, (1/2:ℝ)^(n+1-i)) := (mul_sum _ _ _).symm
    _ ≤ c * (1/2) := mul_le_mul_of_nonneg_left (dyadic n) (by unfold c; positivity)
    _ = _ := by unfold c; ring

theorem factorial (hp : Recurrence p m) (hn : n ≤ m) : |p n| ≤ (n.factorial:ℝ)/2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · subst n
      simp [hp.zero]
    have h1 : 1 ≤ n := by omega
    have h2 : (0:ℝ) < n := by positivity
    have hc := convolution (n := n) (p := p) (fun i hi => ih i hi (by omega))
    rw [hp.step n h1 hn, abs_mul, abs_of_pos (show 0 < 2/(n:ℝ) by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))
    field_simp
    linarith only [hc, forcing h1]

#print axioms choose_bound
#print axioms dyadic
#print axioms forcing
#print axioms convolution
#print axioms factorial
end
end Periodic.CriticalDegree

