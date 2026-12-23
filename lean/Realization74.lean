import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Finite summation by parts and compensated arithmetic. -/
namespace Filter74.Realization
open Finset
set_option maxHeartbeats 550000

/-- Slopes entering a node, with artificial exterior slopes -1 and 0. -/
theorem summation (B y s v : ℕ → ℝ) (hs : s 0 = -1) (hv : v 0 = 0)
    (h : ∀ i, s (i+1) * (y (i+1) - y i) = v (i+1) * (B (i+1) - B i))
    (n : ℕ) :
    ∑ i ∈ range n, (s (i+1) - s i) * y i =
    y 0 + (∑ i ∈ range n, B i * (v (i+1) - v i)) +
    s n * y n - v n * B n := by
  induction n with
  | zero => simp [hs,hv]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    linarith only [h n]

theorem drift (p x y : ℝ) :
    2*(p+(x+3)*y) - 3*(p+(x+2)*y) + (p+x*y) = 0 ∧
    (p+(x+3)*y) - 3*(p+(x+1)*y) + 2*(p+x*y) = 0 := by
  constructor <;> ring

theorem bounded {a b c s G : ℝ} (ha : |a| ≤ G) (hb : |b| ≤ G) (hc : |c| ≤ G)
    (hs : |s| ≤ 3/2) :
    |s+(a-3*b+2*c)/2| ≤ 3/2+3*G := by
  rw [abs_le] at ha hb hc hs ⊢
  constructor <;> linarith

theorem unique_code {x y m k : ℤ} (hx : 2*|x| < m) (hy : 2*|y| < m)
    (h : x-y = k*m) : x = y := by
  have hm : 0 < m := by linarith [abs_nonneg x]
  rcases lt_trichotomy k 0 with hneg | hz | hpos
  · have : k ≤ -1 := by omega
    linarith [mul_le_mul_of_nonneg_right this hm.le, neg_le_abs x, le_abs_self y]
  · rw [hz, zero_mul] at h
    exact sub_eq_zero.mp h
  · have : 1 ≤ k := by omega
    linarith [mul_le_mul_of_nonneg_right this hm.le, le_abs_self x, neg_le_abs y]

theorem perturb {S T q r w u B H D : ℝ} (hr : 0 ≤ r)
    (hS : |S| ≤ B) (hd : |S - T| ≤ D) (hw : |w-u| ≤ H)
    (hD : |q-r| *B + H ≤ (1-r)*D) :
    |(q*S+w) - (r*T+u)| ≤ D := by
  rw [show q*S+w-(r*T+u) = (q-r)*S+r*(S-T)+(w-u) by ring]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_add_le ((q-r)*S) (r*(S-T))
  rw [abs_mul,abs_mul,abs_of_nonneg hr] at h1
  have hh := mul_le_mul_of_nonneg_left hS (abs_nonneg (q-r))
  have he := mul_le_mul_of_nonneg_left hd hr
  linarith

/-- The invariant controls state error plus the retained remainder. -/
theorem recycle {q s t u v e f w h : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : |s+e-t| ≤ h) (he : |e| ≤ h) (hf : |f| ≤ h)
    (hu : u+f = q*s+w+e) (hv : v=q*t+w) :
    |u+f-v| ≤ h ∧ |u-v| ≤ 2*h := by
  have hx : |u+f-v| ≤ h := by
    rw [hu,hv,show q*s+w+e-(q*t+w)=q*(s+e-t)+(1-q)*e by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hq,abs_of_nonneg (sub_nonneg.mpr hq')]
    linarith [mul_le_mul_of_nonneg_left hs hq,
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hq')]
  refine ⟨hx, ?_⟩
  rw [abs_le] at hx hf ⊢
  constructor <;> linarith

theorem round_remainder {a b s : ℤ} (hb : 0 < b)
    (h : s = (2*a+b)/(2*b)) :
    -b ≤ 2*(a-b*s) ∧ 2*(a-b*s) < b := by
  have hr := Int.emod_nonneg (2*a+b) (by omega : 2*b ≠ 0)
  have hr' := Int.emod_lt_of_pos (2*a+b) (by omega : 0 < 2*b)
  have he := Int.emod_add_mul_ediv (2*a+b) (2*b)
  rw [← h] at he
  constructor <;> linarith

theorem register {s t q w a : ℝ} (hq : 0 ≤ q) (ha : |s| ≤ a)
    (hw : |w|+1 ≤ (1-q)*a) (hr : |t-q*s-w| ≤ 1) : |t| ≤ a := by
  rw [show t = q*s+w+(t-q*s-w) by ring]
  have hu := abs_add_le (q*s) w
  rw [abs_mul,abs_of_nonneg hq] at hu
  linarith [abs_add_le (q*s+w) (t-q*s-w), mul_le_mul_of_nonneg_left ha hq]

end Filter74.Realization
#print axioms Filter74.Realization.summation
#print axioms Filter74.Realization.drift
#print axioms Filter74.Realization.bounded
#print axioms Filter74.Realization.unique_code
#print axioms Filter74.Realization.perturb
#print axioms Filter74.Realization.recycle
#print axioms Filter74.Realization.round_remainder
#print axioms Filter74.Realization.register
