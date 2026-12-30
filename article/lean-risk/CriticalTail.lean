import CriticalLog
namespace Periodic.CriticalTail
open CriticalChains CriticalLog Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- The pointwise majorant required from the degree-m correction. -/
def LocalEstimate (P : ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ x : ℝ, m*|x| ≤ 1 → |residual P x| ≤ 4*(m*|x|)^(m+2)

def budget (m : ℕ) : ℝ := 8*(m:ℝ)^2*(1/8:ℝ)^m

def width (r : ℝ) (n : ℕ) : ℝ := |a n| + b r n

variable {P : ℝ → ℝ} {r x : ℝ} {m n N : ℕ}

theorem width_step (hr : 0 < r) (n : ℕ) :
    width r n - width r (n+1) = (a n)^2/2 + (b r (n+1))^2/2 := by
  have he := (reverse_step hr n).2.2
  unfold F at he
  unfold width
  rw [abs_of_neg (left n).2, abs_of_neg (left (n+1)).2, a, F]
  linarith

theorem small_left (hn : 32*m ≤ n) : m*|a n| ≤ (1/8:ℝ) := by
  have hm : (32:ℝ)*m ≤ n := by exact_mod_cast hn
  linarith [left_decay n, mul_le_mul_of_nonneg_right hm (abs_nonneg (a n))]

theorem small_right (hr : 0 < r) (hu : r ≤ 4) (hn : 32*m ≤ n) :
    m*|b r n| ≤ (1/8:ℝ) := by
  have hm : (32:ℝ)*m ≤ n := by exact_mod_cast hn
  have hp := (reverse_step hr n).1
  rw [abs_of_pos hp]
  linarith [right_decay hr hu n, mul_le_mul_of_nonneg_right hm hp.le]

theorem scale (hP : LocalEstimate P m) (hx : m*|x| ≤ (1/8:ℝ)) :
    |residual P x| ≤ budget m * (x^2/2) := by
  calc
    _ ≤ 4*(m*|x|)^(m+2) := hP x (by linarith)
    _ = 4*(m*|x|)^m * (m*|x|)^2 := by rw [pow_add, mul_assoc]
    _ ≤ 4*(1/8:ℝ)^m * (m*|x|)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx m) (by norm_num)
    _ = _ := by rw [mul_pow, sq_abs]; unfold budget; ring

theorem step (hr : 0 < r) (hu : r ≤ 4) (hP : LocalEstimate P m) (hn : 32*m ≤ n) :
    |center r P (n+1) - center r P n| ≤ budget m * (width r n - width r (n+1)) := by
  rw [center_step hr, width_step hr, mul_add]
  exact (abs_add_le _ _).trans (add_le_add (scale hP (small_left hn))
    (scale hP (small_right hr hu (show 32*m ≤ n+1 by omega))))

/-- Finite tail estimate with the unused width retained. -/
theorem finite (hr : 0 < r) (hu : r ≤ 4) (hP : LocalEstimate P m)
    (hn : 32*m ≤ n) (hN : n ≤ N) :
    |center r P N - center r P n| ≤ budget m * (width r n - width r N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N he ih =>
    have h := step hr hu hP (hn.trans he)
    have ht := abs_sub_le (center r P (N+1)) (center r P N) (center r P n)
    linarith only [h,ht,ih]

theorem infinite (hr : 0 < r) (hu : r ≤ 4) (hP : LocalEstimate P m)
    (hp : ContinuousAt P 0) (hn : 32*m ≤ n) :
    |phase r - center r P n| ≤ budget m * width r n := by
  apply le_of_tendsto (((center_limit hr hu hp).sub_const (center r P n)).abs)
  filter_upwards [eventually_ge_atTop n] with N hN
  apply (finite hr hu hP hn hN).trans
  have h : 0 ≤ width r N := add_nonneg (abs_nonneg _) (reverse_step hr N).1.le
  exact mul_le_mul_of_nonneg_left (sub_le_self _ h) (by unfold budget; positivity)

theorem width_bound (hr : 0 < r) (hu : r ≤ 4) (m : ℕ) :
    m * width r (32*m) ≤ (3/16:ℝ) := by
  have h := left_decay (32*m)
  have h' := right_decay hr hu (32*m)
  push_cast at h h'
  unfold width
  linarith only [h,h']

/-- Equation (5) with the negative-side factor two retained instead of four. -/
theorem sharpened (hr : 0 < r) (hu : r ≤ 4) (hP : LocalEstimate P m)
    (hp : ContinuousAt P 0) :
    |phase r - center r P (32*m)| ≤ 3/2*m*(1/8:ℝ)^m := by
  apply (infinite hr hu hP hp le_rfl).trans
  unfold budget
  have h := mul_le_mul_of_nonneg_left (width_bound hr hu m)
    (show 0 ≤ 8*(m:ℝ)*(1/8:ℝ)^m by positivity)
  linarith only [h]

theorem equation_five (hr : 0 < r) (hu : r ≤ 4) (hP : LocalEstimate P m)
    (hp : ContinuousAt P 0) :
    |phase r - center r P (32*m)| ≤ 2*m*(1/8:ℝ)^m := by
  apply (sharpened hr hu hP hp).trans
  linarith only [show 0 ≤ m*(1/8:ℝ)^m by positivity]

#print axioms width_step
#print axioms small_left
#print axioms small_right
#print axioms scale
#print axioms step
#print axioms finite
#print axioms infinite
#print axioms width_bound
#print axioms sharpened
#print axioms equation_five
end
end Periodic.CriticalTail

