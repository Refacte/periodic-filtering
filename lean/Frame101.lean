import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Filter101.Frame101
set_option maxHeartbeats 2000000

theorem stepRoom (w a b u : ℝ) (hw : 36 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : u ≤ (1+10.5/w)*a+b+0.01/w*(u+a)) :
    u ≤ (1+12/w)*a+2*b := by
  have h0 : 0 < w := by linarith
  field_simp at h ⊢
  by_contra! hh
  have q : 0 ≤ (w-36)*a := mul_nonneg (by linarith) ha
  have r : 0 ≤ (w-36)*b := mul_nonneg (by linarith) hb
  have p : 0 ≤ (w-36)^2*b := mul_nonneg (sq_nonneg _) hb
  nlinarith [mul_le_mul_of_nonneg_left h h0.le, mul_lt_mul_of_pos_left hh
    (show 0 < w-0.01 by linarith)]

theorem telescoping (w : ℝ) (hw : 0 < w) (n : ℕ) :
    ∏ i ∈ range n, (1 + 1/(w+i)) = (w+n)/w := by
  induction n with
  | zero => simp [hw.ne']
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.cast_succ]
    have h : 0 < w+n := by positivity
    field_simp
    ring

theorem frameProduct (w : ℝ) (hw : 0 < w) (n : ℕ) :
    ∏ i ∈ range n, (1 + 12/(w+i)) ≤ ((w+n)/w)^12 := by
  rw [← telescoping w hw n, ← prod_pow]
  refine prod_le_prod (fun _ _ => by positivity) ?_
  intro i _
  have a := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(w+i) by
    have : 0 ≤ 1/(w+i) := by positivity
    linarith) 12
  norm_num at a
  convert a using 1
  ring

theorem withForcing (f : ℕ → ℝ) (v : ℕ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ i, 1 ≤ f i) (hv : ∀ i, v (i+1) ≤ f i*v i+b) (n : ℕ) :
    v n ≤ (∏ i ∈ range n, f i)*(v 0+n*b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.cast_succ]
    have hp : 1 ≤ ∏ i ∈ range n, f i := one_le_prod (fun i _ => hf i)
    have hk := mul_le_mul_of_nonneg_left ih (show 0 ≤ f n by linarith [hf n])
    have hc : 1 ≤ (∏ i ∈ range n, f i)*f n := one_le_mul_of_one_le_of_one_le hp (hf n)
    linarith [hv n, mul_le_mul_of_nonneg_right hc hb]

theorem iterateBound (f : ℕ → ℝ) (r b : ℝ) (hf : f 0 ≤ r)
    (hd : ∀ j, f j ≤ 2*r → f (j+1) ≤ f j+b)
    (hb : 0 ≤ b) (n : ℕ) (hn : n*b ≤ r) :
    f n ≤ r+n*b := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Nat.cast_succ] at *
    have a := ih (by linarith)
    linarith [hd n (by linarith)]

theorem polynomialTail (f b R : ℝ) (hR : 0 ≤ R)
    (hb : f ≤ b) : R*f^5 ≤ R*b*f^4 := by
  nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ R*f^4 by positivity)]

#print axioms stepRoom
#print axioms telescoping
#print axioms frameProduct
#print axioms withForcing
#print axioms iterateBound
#print axioms polynomialTail

end Filter101.Frame101
end
