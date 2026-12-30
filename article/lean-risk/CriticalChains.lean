import EscapeLimit
import Mathlib.Data.Real.Sqrt
namespace Periodic.CriticalChains
open Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

def F (x : ℝ) : ℝ := x + x^2/2

def a : ℕ → ℝ
  | 0 => -1
  | n+1 => F (a n)

def b (r : ℝ) : ℕ → ℝ
  | 0 => r
  | n+1 => Real.sqrt (1+2*b r n) - 1

variable {r : ℝ}

theorem left (n : ℕ) : -1 ≤ a n ∧ a n < 0 := by
  induction n with
  | zero => norm_num [a]
  | succ n ih =>
    rw [a, F]
    constructor
    · nlinarith [ih.1]
    · nlinarith [ih.2, mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ a n+1 by linarith [ih.1]) ih.2.le]

theorem reverse_step (hr : 0 < r) (n : ℕ) :
    0 < b r n ∧ 0 < b r (n+1) ∧ F (b r (n+1)) = b r n := by
  have hb : 0 < b r n := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [b, sub_pos]
      apply Real.lt_sqrt_of_sq_lt
      linarith
  refine ⟨hb, ?_, ?_⟩
  · rw [b, sub_pos]
    apply Real.lt_sqrt_of_sq_lt
    linarith
  · unfold F
    rw [b]
    nlinarith [Real.sq_sqrt (show 0 ≤ 1+2*b r n by positivity)]

theorem right (hr : 0 < r) (hu : r ≤ 4) (n : ℕ) : b r n ≤ 4 ∧ b r (n+1) ≤ 2 := by
  have hb : b r n ≤ 4 := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      have he := (reverse_step hr n).2.2
      unfold F at he
      nlinarith
  refine ⟨hb, ?_⟩
  have he := (reverse_step hr n).2.2
  unfold F at he
  nlinarith

theorem left_recip (n : ℕ) : (n:ℝ)+2 ≤ 2 / (-a n) := by
  induction n with
  | zero => norm_num [a]
  | succ n ih =>
    have h := (left n).2
    have h' := (left (n+1)).2
    have hstep : 2/(-a n) + 1 ≤ 2/(-a (n+1)) := by
      have hn := neg_pos.mpr h
      have hn' := neg_pos.mpr h'
      rw [le_div_iff₀ hn', div_add_one hn.ne', div_mul_eq_mul_div, div_le_iff₀ hn]
      rw [a, F]
      nlinarith [pow_nonneg hn.le 3]
    rw [Nat.cast_succ]
    linarith

theorem right_recip (hr : 0 < r) (hu : r ≤ 4) (n : ℕ) :
    (n:ℝ) ≤ 4 / b r n := by
  induction n with
  | zero => simp only [b, Nat.cast_zero]; positivity
  | succ n ih =>
    obtain ⟨hp,hq,he⟩ := reverse_step hr n
    have hstep : 4/b r n + 1 ≤ 4/b r (n+1) := by
      field_simp
      rw [← he, F]
      have hh := (right hr hu n).2
      nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (b r (n+1)))]
    rw [Nat.cast_succ]
    linarith

theorem left_decay (n : ℕ) : (n:ℝ) * |a n| ≤ 2 := by
  rw [abs_of_neg (left n).2]
  have hp := neg_pos.mpr (left n).2
  linarith [(le_div_iff₀ hp).mp (left_recip n)]

theorem right_decay (hr : 0 < r) (hu : r ≤ 4) (n : ℕ) :
    (n:ℝ) * b r n ≤ 4 :=
  (le_div_iff₀ (reverse_step hr n).1).mp (right_recip hr hu n)

theorem decay {u : ℕ → ℝ} {C : ℝ} (h : ∀ n : ℕ, (n:ℝ)*|u n| ≤ C) :
    Tendsto u atTop (𝓝 0) := by
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C
  have hl := hu.neg
  rw [neg_zero] at hl
  have he : ∀ᶠ n : ℕ in atTop, |u n| ≤ C / n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
    rw [mul_comm]
    exact h n
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (he.mono fun n h' => (abs_le.mp h').1) (he.mono fun n h' => (abs_le.mp h').2)

theorem left_limit : Tendsto a atTop (𝓝 0) := decay left_decay

theorem right_limit (hr : 0 < r) (hu : r ≤ 4) : Tendsto (b r) atTop (𝓝 0) := by
  apply decay (C := 4)
  intro n
  rw [abs_of_pos (reverse_step hr n).1]
  exact right_decay hr hu n

#print axioms left
#print axioms reverse_step
#print axioms right
#print axioms left_recip
#print axioms right_recip
#print axioms left_decay
#print axioms right_decay
#print axioms decay
#print axioms left_limit
#print axioms right_limit
end
end Periodic.CriticalChains

