import Walk123

namespace Filter124.Down

open Finset Filter123.Walk

-- The flat prefix realizes the same energy with only negative parts charged.
theorem flat_loss (n : ℕ) (hn : 0 < n) (x : ℝ) (hx : 0 < x) :
    HasSum (fun i => (max 0 (-(flat n x i)))^2) (x^2/(n : ℝ)) := by
  have h (i : ℕ) : 0 ≤ -(flat n x i) := by
    unfold flat
    split
    · exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le)
        (by positivity))
    · exact neg_nonneg.mpr le_rfl
  simpa only [max_eq_right (h _), neg_sq] using (flat_data n hn x).2

-- Positive increments need not be bounded, or even square summable.
theorem energy (a : ℕ → ℝ) (ha : ∀ n : ℕ, 0 < n → 0 < a n) (B : ℝ) :
    (∀ v : ℕ → ℝ, Summable (fun i => (max 0 (-(v i)))^2) →
      (∑' i, (max 0 (-(v i)))^2) < B^2 →
      ∀ n : ℕ, 0 < n → 0 < a n + ∑ i ∈ range n, v i) ↔
    ∀ n : ℕ, 0 < n → (n : ℝ) * B^2 ≤ (a n)^2 := by
  constructor
  · intro h n hn
    by_contra! hm
    have hs := flat_loss n hn (a n) (ha n hn)
    have he : (∑' i, (max 0 (-(flat n (a n) i)))^2) < B^2 := by
      rw [hs.tsum_eq, div_lt_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm]
      exact hm
    exact (ne_of_gt (h _ hs.summable he n hn)) (flat_data n hn (a n)).1
  · intro h v hs he n hn
    have hc := safe (a n) B (ha n hn) n hn (h n hn) (fun i => -max 0 (-(v i)))
        (by simpa only [neg_sq] using hs) (by simpa only [neg_sq] using he)
    refine hc.trans_le (add_le_add_right (sum_le_sum ?_) _)
    intro i _
    simpa only [neg_neg] using neg_le_neg (le_max_right (0 : ℝ) (-(v i)))

-- The same finite witness works at equality in a closed uniform ball.
theorem cap_witness (x B : ℝ) (hB : 0 ≤ B)
    (n : ℕ) (hn : 0 < n) (hm : x ≤ (n : ℝ) * B) :
    ∃ v : ℕ → ℝ, (∀ i, max 0 (-(v i)) ≤ B) ∧
      x + (∑ i ∈ range n, v i) = 0 ∧ ∀ i ≥ n, v i = 0 := by
  refine ⟨flat n x, ?_, (flat_data n hn x).1, fun i hi => if_neg (not_lt.mpr hi)⟩
  intro i
  refine max_le hB ?_
  unfold flat
  split
  · rw [neg_div, neg_neg, div_le_iff₀ (by positivity : 0 < (n : ℝ)), mul_comm]
    exact hm
  · simpa using hB

theorem uniform (a : ℕ → ℝ)
    (B : ℝ) (hB : 0 ≤ B) :
    (∀ v : ℕ → ℝ, (∀ i, max 0 (-(v i)) ≤ B) →
      ∀ n : ℕ, 0 < n → 0 < a n + ∑ i ∈ range n, v i) ↔
    ∀ n : ℕ, 0 < n → (n : ℝ) * B < a n := by
  constructor
  · intro h n hn
    by_contra! hm
    obtain ⟨v, hcap, hz, _⟩ := cap_witness (a n) B hB n hn hm
    exact (ne_of_gt (h v hcap n hn)) hz
  · intro h v hv n hn
    have hl : (∑ _i ∈ range n, -B) ≤ ∑ i ∈ range n, v i := by
      apply sum_le_sum
      intro i _
      simpa only [neg_neg] using neg_le_neg ((le_max_right (0 : ℝ) (-(v i))).trans (hv i))
    rw [sum_const, card_range, nsmul_eq_mul, mul_neg] at hl
    linarith [h n hn]

#print axioms flat_loss
#print axioms energy
#print axioms cap_witness
#print axioms uniform

end Filter124.Down
