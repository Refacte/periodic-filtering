import CriticalChains
import Mathlib.Topology.Algebra.InfiniteSum.Real
namespace Periodic.CriticalLog
open CriticalChains Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {x r : ℝ}

def D (x : ℝ) : ℝ := 2/x - Real.log |x|

def E (x : ℝ) : ℝ := 2/(2+x) + Real.log (1+x/2) - 1

theorem increment (hx : -1 ≤ x) (h0 : x ≠ 0) : D x - D (F x) = 1 + E x := by
  have hp : 0 < 1+x/2 := by linarith
  have hq : 0 < 2+x := by linarith
  have e : F x = x*(1+x/2) := by unfold F; ring
  unfold D E
  rw [Real.log_abs, Real.log_abs, e, Real.log_mul h0 hp.ne']
  field_simp
  ring

theorem bounds (hx : -1 ≤ x) : 0 ≤ E x ∧ E x ≤ x^2/2 := by
  have hp : 0 < 1+x/2 := by linarith
  have hq : 0 < 2+x := by linarith
  have he : 2/(2+x) = (1+x/2)⁻¹ := by field_simp
  unfold E
  constructor
  · linarith [Real.one_sub_inv_le_log_of_pos hp]
  · have h : 2/(2+x) + x/2 - 1 ≤ x^2/2 := by
      field_simp
      nlinarith [mul_nonneg (show 0 ≤ x+1 by linarith) (sq_nonneg x)]
    linarith [Real.log_le_sub_one_of_pos hp]

theorem left_partial (n : ℕ) : (∑ i ∈ range n, E (a i)) ≤ 1 + a n := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [sum_range_succ, a, F]
    linarith [(bounds (left n).1).2]

theorem right_partial (hr : 0 < r) (n : ℕ) :
    (∑ i ∈ range n, E (b r (i+1))) ≤ r - b r n := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    obtain ⟨_,hp,he⟩ := reverse_step hr n
    unfold F at he
    rw [sum_range_succ]
    linarith [(bounds (show -1 ≤ b r (n+1) by linarith)).2]

theorem left_sum : Summable (fun i => E (a i)) := by
  apply summable_of_sum_range_le (c := 1) (fun i => (bounds (left i).1).1)
  intro n
  linarith [left_partial n, (left n).2]

theorem right_sum (hr : 0 < r) : Summable (fun i => E (b r (i+1))) := by
  apply summable_of_sum_range_le (c := r)
  · intro i
    exact (bounds (by linarith [(reverse_step hr i).2.1])).1
  · intro n
    linarith [right_partial hr n, (reverse_step hr n).1]

def phase (r : ℝ) : ℝ := D r + (∑' i, E (a i)) + ∑' i, E (b r (i+1))

def center (r : ℝ) (P : ℝ → ℝ) (n : ℕ) : ℝ :=
  (D (b r n) + P (b r n)) - (D (a n) + P (a n)) - 2*n - 2

def residual (P : ℝ → ℝ) (x : ℝ) : ℝ := E x - P (F x) + P x

theorem center_step (hr : 0 < r) (P : ℝ → ℝ) (n : ℕ) :
    center r P (n+1) - center r P n = residual P (a n) + residual P (b r (n+1)) := by
  obtain ⟨_,hp,he⟩ := reverse_step hr n
  have ha := increment (left n).1 (left n).2.ne
  have hb := increment (show -1 ≤ b r (n+1) by linarith) hp.ne'
  rw [he] at hb
  unfold center residual
  rw [a, he, Nat.cast_succ]
  linarith only [ha, hb]

theorem telescope (hr : 0 < r) (P : ℝ → ℝ) (n : ℕ) :
    center r P n = D r + (∑ i ∈ range n, E (a i)) + (∑ i ∈ range n, E (b r (i+1)))
      + (P (b r n) - P (a n)) := by
  induction n with
  | zero =>
    have hd : D (-1) = -2 := by norm_num [D]
    simp only [center, b, a, hd, sum_range_zero, Nat.cast_zero]
    ring
  | succ n ih =>
    have h := center_step hr P n
    unfold residual at h
    rw [← a, (reverse_step hr n).2.2] at h
    rw [sum_range_succ, sum_range_succ]
    linarith only [h, ih]

theorem center_limit (hr : 0 < r) (hu : r ≤ 4) {P : ℝ → ℝ} (hp : ContinuousAt P 0) :
    Tendsto (center r P) atTop (𝓝 (phase r)) := by
  have hl := (tendsto_const_nhds (x := D r)).add left_sum.hasSum.tendsto_sum_nat
  have hr' := hl.add (right_sum hr).hasSum.tendsto_sum_nat
  have hc := (hp.tendsto.comp (right_limit hr hu)).sub (hp.tendsto.comp left_limit)
  rw [sub_self] at hc
  have h := hr'.add hc
  rw [add_zero] at h
  exact h.congr' (Eventually.of_forall fun n => (telescope hr P n).symm)

#print axioms increment
#print axioms bounds
#print axioms left_partial
#print axioms right_partial
#print axioms left_sum
#print axioms right_sum
#print axioms center_step
#print axioms telescope
#print axioms center_limit
end
end Periodic.CriticalLog

