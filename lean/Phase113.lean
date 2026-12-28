import Integral113
noncomputable section
namespace Filter113.Phase
set_option maxHeartbeats 1800000

theorem enclosure (x t e s : ℝ) (hs : s^2=1)
    (h : |x-t| ≤ e) (margin : s*t < -e) : s*x < 0 := by
  have hc : s=1 ∨ s= -1 := eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rcases abs_le.mp h with ⟨l,u⟩
  rcases hc with h1|h1 <;> rw [h1] at margin ⊢ <;> linarith

theorem leastOnset (B : ℕ → ℝ) (a b : ℕ)
    (early : (-1:ℝ)^a * B a < 0)
    (late : ∀ j ≥ b, 0 < (-1:ℝ)^j * B j) :
    ∃ N, a < N ∧ N ≤ b ∧ (∀ j ≥ N, 0 < (-1:ℝ)^j*B j) ∧
      (∀ m < N, ∃ j ≥ m, (-1:ℝ)^j * B j ≤ 0) ∧
      0 ≤ B (N-1) * B N := by
  classical
  let P (m : ℕ) := ∀ j ≥ m, 0 < (-1:ℝ)^j * B j
  have hp : ∃ m, P m := ⟨b,late⟩
  let N := Nat.find hp
  have h : P N := Nat.find_spec hp
  have h0 : a < N := by
    by_contra! hn
    exact (not_lt_of_ge early.le) (h a hn)
  have before : ∀ m < N, ∃ j ≥ m, (-1:ℝ)^j * B j ≤ 0 := by
    intro m hm
    have hm' : ¬P m := Nat.find_min hp hm
    unfold P at hm'
    push Not at hm'
    exact hm'
  refine ⟨N,h0,Nat.find_min' hp late,h,before,?_⟩
  obtain ⟨j,hj,hb⟩ := before (N-1) (by omega)
  have hj' : j < N := by
    by_contra! hge
    exact (not_lt_of_ge hb) (h j hge)
  have hj'' : N = j+1 := by omega
  have he := h N le_rfl
  rw [hj'',pow_succ] at he
  rw [hj'',Nat.add_sub_cancel]
  have hg := mul_nonpos_of_nonpos_of_nonneg hb he.le
  have hh := Filter111.Parity.character j
  have hc : (-1:ℝ)^j = 1 ∨ (-1:ℝ)^j = -1 :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rcases hc with s|s <;> rw [s] at hg <;> linarith

#print axioms enclosure
#print axioms leastOnset
end Filter113.Phase
end
