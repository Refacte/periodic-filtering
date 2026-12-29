import Shortcut134

namespace Filter135.Bank
noncomputable section
open Finset Filter134.Shortcut
set_option maxHeartbeats 1500000
def fee : ℝ := 0.0000001 * 370^14

theorem fee_pos : 0 < fee := by unfold fee; norm_num

theorem lower {j : ℝ} (h : 370 ≤ j) : (359:ℝ)^12 ≤ pencil (j-10) := by
  rw [show (359:ℝ)^12 = ∏ _i ∈ range 6, (359:ℝ)^2 by norm_num]
  apply prod_le_prod
  · intros; norm_num
  · intro i hi
    have b := (pair_bounds (x:=j-10) (by linarith) hi).2.2
    unfold pair
    nlinarith

theorem upper {k : ℝ} (h : 370 ≤ k) : pencil (k-8) ≤ k^12 := by
  rw [show k^12 = ∏ _i ∈ range 6, k^2 by simp [←pow_mul]]
  apply prod_le_prod
  · intro i hi
    exact (pair_bounds (x:=k-8) (by linarith) hi).1.le
  · intro i hi
    unfold pair
    nlinarith [sq_nonneg (2*(i:ℝ)+1)]

theorem init {j x : ℝ} (hj : 370 ≤ j) (hx : 0.00002765 ≤ x) :
    fee/(2*(j-1)) ≤ pencil (j-10)*x := by
  apply le_trans _ (mul_le_mul (lower hj) hx (by norm_num) (by have := lower hj; positivity))
  apply (div_le_iff₀ (by linarith : 0 < 2*(j-1))).mpr
  unfold fee
  linarith

theorem pay {k : ℝ} (h : 370 ≤ k) :
    fee/(2*(k+1)) + pencil (k-8)*(fee/k^14) ≤ fee/(2*(k-1)) := by
  have kp : 0 < k := by linarith
  have km : 0 < k-1 := by linarith
  have fp := fee_pos
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (upper h)
    (show 0 ≤ fee/k^14 by positivity)) _)
  field_simp
  linarith

theorem propagate {k x y : ℝ} (h : 370 ≤ k)
    (hx : fee/(2*(k-1)) ≤ pencil (k-10)*x)
    (hy : (k-21)/(k+3)*x - fee/k^14 ≤ y) :
    fee/(2*(k+1)) ≤ pencil (k-8)*y := by
  have px := pencil_pos (x:=k-8) (by linarith)
  have id : pencil (k-8)*((k-21)/(k+3)) = pencil (k-10) := by
    rw [←mul_div_assoc,div_eq_iff (by linarith : k+3 ≠ 0)]
    have t := step (k-10)
    rw [show k-10+2 = k-8 by ring] at t
    linarith
  have hh := mul_le_mul_of_nonneg_left hy px.le
  rw [mul_sub,←mul_assoc,id] at hh
  linarith only [pay h,hh,hx]

def idx (j : ℝ) (n : ℕ) := j + 2*n

theorem reserve (j : ℝ) (d : ℕ → ℝ) (hj : 370 ≤ j)
    (h0 : 0.00002765 ≤ d 0) (N : ℕ)
    (h : ∀ n < N, (idx j n-21)/(idx j n+3)*d n - fee/(idx j n)^14 ≤ d (n+1)) :
    0 < d N := by
  have a (n : ℕ) : 370 ≤ idx j n := by
    unfold idx
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have inv : ∀ n ≤ N, fee/(2*(idx j n-1)) ≤ pencil (idx j n-10)*d n := by
    intro n
    induction n with
    | zero => intro; simpa [idx] using init hj h0
    | succ n ih =>
      intro lt
      have v := propagate (a n) (ih (by omega)) (h n lt)
      rw [show idx j (n+1)-1=idx j n+1 by unfold idx; push_cast; ring,
          show idx j (n+1)-10=idx j n-8 by unfold idx; push_cast; ring]
      exact v
  have pp := pencil_pos (x:=idx j N-10) (by linarith [a N])
  exact pos_of_mul_pos_right (lt_of_lt_of_le
    (div_pos fee_pos (by linarith [a N])) (inv N le_rfl)) pp.le

#print axioms fee_pos
#print axioms lower
#print axioms upper
#print axioms init
#print axioms pay
#print axioms propagate
#print axioms reserve
end
end Filter135.Bank
