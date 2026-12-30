import BiasPrior
namespace Periodic.BiasMinimax
open Finset
noncomputable section
set_option maxHeartbeats 1700000
variable {n : ℕ} {p q t : ℝ} {a b c : ℕ → ℝ}
open BiasPrior

def achievable (n : ℕ) (p q : ℝ) : Set ℝ :=
  {u | ∃ c, ∀ j ≤ n, risk p q c j ≤ u}

def BayesFloor (n : ℕ) (p q t : ℝ) (a : ℕ → ℝ) :=
  ∀ c, t ≤ avg n a (risk p q c)

theorem lower (hp : 0 < p) (hq : 0 < q) (ha : law n a)
    (h0 : b 0 = 0) (hn : b (n+1) = 1) (h : balance n p q a b)
    (hr : ∀ j ≤ n, risk p q b j = t) : BayesFloor n p q t a := by
  intro c
  rw [excess h0 hn h, average_equal ha hr]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro j hj
  apply mul_nonneg (ha.1 j (Nat.le_of_lt_succ (mem_range.mp hj)))
  unfold gap
  positivity

theorem least (ha : law n a) (hl : BayesFloor n p q t a)
    (hr : ∀ j ≤ n, risk p q b j = t) : IsLeast (achievable n p q) t := by
  refine ⟨⟨b,fun j hj => (hr j hj).le⟩,?_⟩
  rintro u ⟨c,hc⟩
  exact (hl c).trans (average_le ha hc)

theorem rigidity (hp : 0 < p) (hq : 0 < q) (ha : law n a) (hw : ∀ j ≤ n, 0 < a j)
    (h0 : b 0 = 0) (hn : b (n+1) = 1) (h : balance n p q a b)
    (hr : ∀ j ≤ n, risk p q b j = t) (hc : ∀ j ≤ n, risk p q c j ≤ t) :
    ∀ j ≤ n+1, c j = b j := by
  have he := average_le ha hc
  rw [excess h0 hn h, average_equal ha hr] at he
  have hgn : ∀ j ∈ range (n+1), 0 ≤ a j * gap p q b c j := by
    intro j hj
    apply mul_nonneg (ha.1 j (Nat.le_of_lt_succ (mem_range.mp hj)))
    unfold gap
    positivity
  have hz : avg n a (gap p q b c) = 0 :=
    le_antisymm (by linarith only [he]) (sum_nonneg hgn)
  have edge (j : ℕ) (hj : j ≤ n) : c j = b j ∧ c (j+1) = b (j+1) := by
    have z := (sum_eq_zero_iff_of_nonneg hgn).mp hz j (mem_range.mpr (Nat.lt_succ_of_le hj))
    have g := (mul_eq_zero.mp z).resolve_left (hw j hj).ne'
    unfold gap at g
    constructor
    · by_contra hne
      have h1 := mul_pos hq (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      exact (add_pos_of_pos_of_nonneg h1 (mul_nonneg hp.le (sq_nonneg _))).ne' g
    · by_contra hne
      have h1 := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      exact (add_pos_of_nonneg_of_pos (mul_nonneg hq.le (sq_nonneg _)) h1).ne' g
  intro j hj
  cases j with
  | zero => exact (edge 0 (Nat.zero_le _)).1
  | succ j => exact (edge j (Nat.le_of_succ_le_succ hj)).2

/-- A valid equalizer determines the value, its unique optimal correction on
the observations, and a positive least favorable distribution. -/
theorem certificate (hp : 0 < p) (hq : 0 < q) (hi : inside n b)
    (h0 : b 0 = 0) (hn : b (n+1) = 1) (hr : ∀ j ≤ n, risk p q b j = t) :
    IsLeast (achievable n p q) t ∧
    (∀ c, (∀ j ≤ n, risk p q c j ≤ t) → ∀ j ≤ n+1, c j = b j) ∧
    ∃ a, law n a ∧ (∀ j ≤ n, 0 < a j) ∧ balance n p q a b ∧ BayesFloor n p q t a := by
  obtain ⟨a,ha,hw,h⟩ := normalized hp hq hi
  have hl := lower hp hq ha h0 hn h hr
  exact ⟨least ha hl hr,fun _ hc => rigidity hp hq ha hw h0 hn h hr hc, a,ha,hw,h,hl⟩

#print axioms lower
#print axioms least
#print axioms rigidity
#print axioms certificate
end
end Periodic.BiasMinimax
