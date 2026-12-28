import Innovation129
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Filter130.Station
open Filter129.Innovation Finset

noncomputable def prod (a b : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), a i * b (n-i)

def starts (a : ℕ → ℝ) (k : ℕ) := ∀ i < k, a i = 0

theorem vanish {a b : ℕ → ℝ} {k l : ℕ} (ha : starts a k) (hb : starts b l) :
    starts (prod a b) (k+l) := by
  intro n hn
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  by_cases h : i < k
  · simp [ha i h]
  · have hu : n-i < l := by omega
    simp [hb (n-i) hu]

theorem block {x v c : ℕ → ℝ} {k : ℕ}
    (h : starts x k) (eq : ∀ i, x i = v i + prod c (prod x x) i) :
    ∀ i < 2*k, x i = v i := by
  intro i hi
  have hc : starts c 0 := by intro j hj; omega
  rw [eq i, vanish hc (vanish h h) i (by omega), add_zero]

theorem bootstrap {x v e : ℕ → ℝ} {B : ℝ}
    (hv : ∀ i, |v i| ≤ B) (he : ∀ i, e i ≤ B)
    (step : ∀ i, (∀ j < i, |x j| ≤ 2*B) → |x i - v i| ≤ e i) :
    ∀ i, |x i| ≤ 2*B ∧ |x i - v i| ≤ e i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hs := step i (fun j hj => (ih j hj).1)
    exact ⟨by linarith [abs_sub_abs_le_abs_sub (x i) (v i), hv i,he i],hs⟩

theorem perturb (x y u v r a b : ℝ) (hr : 0 ≤ r)
    (hu : |x-u| ≤ a) (hv : |y-v| ≤ b) :
    negpart (y-r*x) ≤ negpart (v-r*u) + (b+r*a) := by
  have ha := le_trans (abs_nonneg _) hu
  have hb := le_trans (abs_nonneg _) hv
  have hp : 0 ≤ negpart (v-r*u) := le_max_left _ _
  have hn : -(v-r*u) ≤ negpart (v-r*u) := le_max_right _ _
  apply max_le
  · exact add_nonneg hp (add_nonneg hb (mul_nonneg hr ha))
  · linarith [mul_le_mul_of_nonneg_left (abs_le.mp hu).2 hr, (abs_le.mp hv).1]

theorem paid (x y u v r a b t : ℝ) (hr : 0 ≤ r) (hs : r < 1) (ht : 0 < t)
    (hu : |x-u| ≤ a) (hv : |y-v| ≤ b) :
    negpart (y-r*x)^2 / (1-r^2) ≤
    (1+t) * (negpart (v-r*u)^2 / (1-r^2)) +
      (1+1/t)*((b+r*a)^2/(1-r^2)) := by
  have hd : 0 < 1-r^2 := by nlinarith
  have h0 : 0 ≤ negpart (y-r*x) := le_max_left _ _
  have hl := pow_le_pow_left₀ h0 (perturb x y u v r a b hr hu hv) 2
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hd.le
  apply hl.trans
  generalize negpart (v-r*u) = z
  generalize b+r*a = w
  field_simp
  nlinarith [sq_nonneg (t*z-w)]

theorem energy (x v e r : ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, r i < 1)
    (he : ∀ i, |x i-v i| ≤ e i) (n : ℕ) :
    ∑ i ∈ range n, debit x r i ≤ (1+t) * ∑ i ∈ range n, debit v r i +
      (1+1/t)*∑ i ∈ range n, (e (i+1)+r i*e i)^2/(1-(r i)^2) := by
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => paid _ _ _ _ _ _ _ _ (hr i) (hs i) ht (he i) (he (i+1))

theorem certificate (x v e r R : ℕ → ℝ) (t : ℝ) (ht : 0 < t)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, r i < 1)
    (he : ∀ i, |x i-v i| ≤ e i) (hR : ∀ i, 1 < R i)
    (tested : ∀ n, negpart (x 0)^2 + (1+t) * ∑ i ∈ range n, debit v r i +
      (1+1/t)*∑ i ∈ range n, (e (i+1)+r i*e i)^2/(1-(r i)^2) ≤ 1)
    (j : ℕ) : 0 < x j + R j := by
  apply test x r R hr hs hR _ j
  intro n
  have h := tested n
  rw [add_assoc] at h
  exact (add_le_add le_rfl (energy x v e r t ht hr hs he n)).trans h

#print axioms vanish
#print axioms block
#print axioms bootstrap
#print axioms perturb
#print axioms paid
#print axioms energy
#print axioms certificate
end Filter130.Station
