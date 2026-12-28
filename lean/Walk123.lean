import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Filter123.Walk

open Finset

-- Squared energy on the whole half-line, evaluated on a single prefix.
theorem prefix_sq (v : ℕ → ℝ) (hs : Summable (fun i => v i ^ 2)) (n : ℕ) :
    (∑ i ∈ range n, v i)^2 ≤ (n : ℝ) * ∑' i, v i ^ 2 := by
  have hc : (∑ i ∈ range n, v i)^2 ≤ (n : ℝ) * ∑ i ∈ range n, v i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ)) v
  exact hc.trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (range n) (fun i _ => sq_nonneg (v i))) (by positivity))

noncomputable def flat (n : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  if i < n then -x / (n : ℝ) else 0

-- The equality perturbation is constant on the prefix and zero beyond it.
theorem flat_data (n : ℕ) (hn : 0 < n) (x : ℝ) :
    x + (∑ i ∈ range n, flat n x i) = 0 ∧
    HasSum (fun i => (flat n x i)^2) (x^2/(n : ℝ)) := by
  have hp : 0 < (n : ℝ) := by positivity
  have h (i : ℕ) (hi : i ∈ range n) : flat n x i = -x / (n : ℝ) :=
    if_pos (mem_range.mp hi)
  constructor
  · rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  · have he : HasSum (fun i => (flat n x i)^2) (∑ i ∈ range n, (flat n x i)^2) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        simp [flat, mt mem_range.mpr hi]
    rw [sum_congr rfl (fun i hi => congrArg (fun t : ℝ => t^2) (h i hi)),
      sum_const, card_range, nsmul_eq_mul] at he
    convert he using 1
    field_simp

theorem safe (x B : ℝ) (hx : 0 < x) (n : ℕ) (hn : 0 < n)
    (hm : (n : ℝ) * B^2 ≤ x^2) (v : ℕ → ℝ)
    (hs : Summable (fun i => v i ^ 2)) (he : (∑' i, v i ^ 2) < B^2) :
    0 < x + ∑ i ∈ range n, v i := by
  have hp : 0 < (n : ℝ) := by positivity
  have h := ((prefix_sq v hs n).trans_lt (mul_lt_mul_of_pos_left he hp)).trans_le hm
  by_contra! hh
  have hw : x ≤ -(∑ i ∈ range n, v i) := by linarith
  nlinarith [pow_le_pow_left₀ hx.le hw 2]

theorem witness (x B : ℝ) (n : ℕ) (hn : 0 < n) (hm : x^2 < (n : ℝ) * B^2) :
    ∃ v : ℕ → ℝ, Summable (fun i => v i ^ 2) ∧ (∑' i, v i ^ 2) < B^2 ∧
      x + (∑ i ∈ range n, v i) = 0 ∧ ∀ i ≥ n, v i = 0 := by
  obtain ⟨ht, hs⟩ := flat_data n hn x
  refine ⟨flat n x, hs.summable, ?_, ht, fun i hi => if_neg (not_lt.mpr hi)⟩
  rw [hs.tsum_eq, div_lt_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm]
  exact hm

-- The sharp threshold for a strict ball includes equality in the margin test.
theorem sharp (a : ℕ → ℝ) (ha : ∀ n : ℕ, 0 < n → 0 < a n) (B : ℝ) :
    (∀ v : ℕ → ℝ, Summable (fun i => v i ^ 2) → (∑' i, v i ^ 2) < B^2 →
      ∀ n : ℕ, 0 < n → 0 < a n + ∑ i ∈ range n, v i) ↔
    ∀ n : ℕ, 0 < n → (n : ℝ) * B^2 ≤ (a n)^2 := by
  constructor
  · intro h n hn
    by_contra! hm
    obtain ⟨v, hs, he, hz, _⟩ := witness (a n) B n hn hm
    exact (ne_of_gt (h v hs he n hn)) hz
  · intro h v hs he n hn
    exact safe (a n) B (ha n hn) n hn (h n hn) v hs he

-- Failure can always be witnessed by equality and a zero tail.
theorem failure (a : ℕ → ℝ) (ha : ∀ n : ℕ, 0 < n → 0 < a n) (B : ℝ) :
    (¬ ∀ v : ℕ → ℝ, Summable (fun i => v i ^ 2) → (∑' i, v i ^ 2) < B^2 →
      ∀ n : ℕ, 0 < n → 0 < a n + ∑ i ∈ range n, v i) ↔
    ∃ n : ℕ, 0 < n ∧ ∃ v : ℕ → ℝ, Summable (fun i => v i ^ 2) ∧
      (∑' i, v i ^ 2) < B^2 ∧ a n + (∑ i ∈ range n, v i) = 0 ∧ ∀ i ≥ n, v i = 0 := by
  constructor
  · rw [sharp a ha B]
    intro h
    push Not at h
    obtain ⟨n, hn, hm⟩ := h
    exact ⟨n, hn, witness (a n) B n hn hm⟩
  · rintro ⟨n, hn, v, hs, he, hz, _⟩ h
    exact (ne_of_gt (h v hs he n hn)) hz

#print axioms prefix_sq
#print axioms flat_data
#print axioms safe
#print axioms witness
#print axioms sharp
#print axioms failure

end Filter123.Walk
