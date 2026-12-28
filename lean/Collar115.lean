import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Filter115.Collar

-- The two crossed terms in the covariance of increasing and decreasing functions.
theorem reverse_pair (a b c d : ℝ) (hab : a ≤ b) (hcd : d ≤ c) :
    a*c + b*d ≤ a*d + b*c := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)]

-- A single outer-circle ratio suffices from mode 227 onwards.
theorem ratio (m R : ℝ) (hm : 227 ≤ m) (hr : 227/216 ≤ R) :
    (m+1)/(m-10) ≤ R := by
  rw [div_le_iff₀ (by linarith : 0 < m-10)]
  nlinarith [mul_nonneg (show 0 ≤ R-227/216 by linarith) (show 0 ≤ m-10 by linarith)]

theorem decrease (a : ℕ → ℝ) (R : ℝ) (hr : 227/216 ≤ R)
    (h : ∀ m ≥ 227, a m ≥ 0)
    (step : ∀ m ≥ 227, a (m+1)*R = a m*((m+1:ℝ)/(m-10))) :
    ∀ m ≥ 227, a m ≤ a 227 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    apply le_trans _ ih
    apply le_of_mul_le_mul_right _ (by linarith : 0 < R)
    rw [step m hm]
    exact mul_le_mul_of_nonneg_left (ratio m R (by exact_mod_cast hm) hr) (h m hm)

theorem combine (x w c a b u v : ℝ)
    (hw : 0 < w) (ha : 0 < a)
    (h1 : a*|w*x-c| ≤ u+v)
    (h2 : u+v < b) (h3 : b ≤ a*|c|) :
    (c < 0 → x < 0) ∧ (0 < c → 0 < x) := by
  have h4 := lt_of_le_of_lt h1 (h2.trans_le h3)
  have hx := lt_of_mul_lt_mul_left h4 ha.le
  constructor
  · intro hc
    rw [abs_of_neg hc] at hx
    by_contra! he
    linarith [(abs_lt.mp hx).2, mul_nonneg hw.le he]
  · intro hc
    rw [abs_of_pos hc] at hx
    by_contra! he
    linarith [(abs_lt.mp hx).1, mul_nonpos_of_nonneg_of_nonpos hw.le he]

theorem scaled_induction (c : ℕ → ℝ) (A : ℝ) (h1 : A ≤ c 230) (h2 : A ≤ c 231)
    (step : ∀ n ≥ 230, c n ≤ c (n+2)) :
    ∀ n ≥ 230, A ≤ c n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases e : n = 230
    · rwa [e]
    by_cases f : n = 231
    · rwa [f]
    have s := step (n-2) (by omega)
    rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at s
    exact (ih (n-2) (by omega) (by omega)).trans s

theorem derivative_budget (l u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : l ≤ 10^4*u + 10^4*v + 10^23*10^(-20:ℤ)*u) :
    l ≤ 10^5*(u+v) := by
  norm_num at h
  linarith

#print axioms reverse_pair
#print axioms ratio
#print axioms decrease
#print axioms combine
#print axioms scaled_induction
#print axioms derivative_budget
end Filter115.Collar
