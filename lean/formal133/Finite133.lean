import Limit132
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open Finset Filter Topology
open Filter132.Abel Filter132.Limit

namespace Filter133.Finite

-- x n is a projected remainder. An initial interval on which x is constant
-- corresponds to a trial solved exactly down from the terminal slot.
theorem head (x q : ℕ → ℝ) (n : ℕ)
    (h : ∀ i, q i = x i - x (i+1)) (C : ℝ) :
    C - ∑ i ∈ range n, q i = C - x 0 + x n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, h]; linarith

theorem antitone_part (x p : ℕ → ℝ) (n : ℕ) (V : ℝ)
    (hm : Antitone p) (hx : ∀ i, |x i| ≤ V) :
    |(∑ i ∈ range n, p i * (x i - x (i+1))) + p n * x n - p 0 * x 0|
      ≤ (p 0 - p n)*V := by
  rw [telescope, add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ range n, |(p (i+1)-p i)*x (i+1)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range n, -(p (i+1)-p i)*V := by
      apply sum_le_sum
      intro i _
      have h := sub_nonpos.mpr (hm (Nat.le_succ i))
      rw [abs_mul, abs_of_nonpos h]
      exact mul_le_mul_of_nonneg_left (hx _) (neg_nonneg.mpr h)
    _ = _ := by rw [← sum_mul, sum_neg_distrib, mass]; ring

theorem reciprocal (x p : ℕ → ℝ) (V : ℝ)
    (hm : Antitone p) (hp : Tendsto p atTop (𝓝 1))
    (hx : ∀ i, |x i| ≤ V) (hz : Tendsto x atTop (𝓝 0)) :
    ∃ S : ℝ, Tendsto (fun n => ∑ i ∈ range n, p i*(x i - x (i+1))) atTop (𝓝 S)
        ∧ |S - p 0*x 0| ≤ (p 0-1)*V := by
  let u : ℕ → ℝ := fun n => 2 - p n
  have hu : Monotone u := fun _ _ h => sub_le_sub_left (hm h) _
  have hu' : Tendsto u atTop (𝓝 1) := by
    simpa only [show (2:ℝ)-1=1 by norm_num] using (tendsto_const_nhds (x:=(2:ℝ))).sub hp
  have ha := representation u x V hu hu' hx hz
  have hb := (((tendsto_const_nhds (x:=x 0)).sub hz).const_mul (2:ℝ)).sub ha
  let S := 2 * (x 0 - 0) - (u 0*x 0 + ∑' i, (u (i+1)-u i)*x (i+1))
  have hs : Tendsto (fun n => ∑ i ∈ range n, p i*(x i-x (i+1))) atTop (𝓝 S) := by
    apply hb.congr'
    apply Eventually.of_forall
    intro n
    change 2 * (x 0 - x n) - (∑ i ∈ range n, u i * (x i - x (i+1))) =
      ∑ i ∈ range n, p i * (x i - x (i+1))
    rw [← sum_range_sub' x n, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [u]
    ring
  refine ⟨S, hs, ?_⟩
  have h := le_of_tendsto_of_tendsto
    (((hs.add (hp.mul hz)).sub (tendsto_const_nhds (x:=p 0*x 0))).abs)
    (((tendsto_const_nhds (x:=p 0)).sub hp).mul (tendsto_const_nhds (x:=V)))
    (Eventually.of_forall fun n => antitone_part x p n V hm hx)
  simpa only [mul_zero, add_zero] using h

theorem first_tail (S p x V : ℝ) (hp : 1 ≤ p) (hx : |x| ≤ V)
    (h : |S - p*x| ≤ (p-1)*V) :
    |S - x| ≤ 2*(p-1)*V := by
  have a := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hp)
  rw [← abs_of_nonneg (sub_nonneg.mpr hp)] at a
  rw [← abs_mul, abs_of_nonneg (sub_nonneg.mpr hp)] at a
  rw [show S-x = S-p*x+(p-1)*x by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem every_tail (S p x y V : ℝ) (hp : 1 ≤ p) (hx : |x| ≤ V) (hy : |y| ≤ V)
    (h : |S - p*x| ≤ (p-1)*V) : |S-y| ≤ 2*p*V := by
  have a := first_tail S p x V hp hx h
  rw [show S-y = S-x+(x-y) by ring]
  have b := abs_sub _ _ |>.trans (add_le_add hx hy)
  exact (abs_add_le _ _).trans (by linarith)

theorem physical_margin {S p x y V C : ℝ}
    (hp : 1 ≤ p) (hu : p ≤ 1003/1000) (hx : |x| ≤ V) (hy : |y| ≤ V)
    (h : |S - p*x| ≤ (p-1)*V) (hc : V ≤ 613/10^8) :
    |(C-S)-(C-y)| < 123/10^7 := by
  rw [show C-S-(C-y) = -(S-y) by ring, abs_neg]
  have v := (abs_nonneg _).trans hx
  have t := mul_le_mul_of_nonneg_right hu v
  linarith [every_tail S p x y V hp hx hy h]

#print axioms head
#print axioms antitone_part
#print axioms reciprocal
#print axioms first_tail
#print axioms every_tail
#print axioms physical_margin
end Filter133.Finite
