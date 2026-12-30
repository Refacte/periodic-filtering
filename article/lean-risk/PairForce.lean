import PoleGram
namespace Periodic.PairForce
noncomputable section
set_option maxHeartbeats 1000000

/-- Coupling an unconstrained left pair to a constrained common suffix. -/
theorem compare {y z u w v : ℝ}
    (left : 0 ≤ (v-w)*(y-z)) (right : (u-w)*(y-z) ≤ 0)
    (tie : y=z → v=w) : |u-w| ≤ |u-v| := by
  rcases lt_trichotomy y z with h|h|h
  · have a : v-w ≤ 0 := nonpos_of_mul_nonneg_left left (by linarith)
    have b : 0 ≤ u-w := nonneg_of_mul_nonpos_left right (by linarith)
    rw [abs_of_nonneg b,abs_of_nonneg (show 0 ≤ u-v by linarith)]
    linarith
  · rw [tie h]
  · have a : 0 ≤ v-w := nonneg_of_mul_nonneg_left left (by linarith)
    have b : u-w ≤ 0 := nonpos_of_mul_nonpos_left right (by linarith)
    rw [abs_of_nonpos b,abs_of_nonpos (show u-v ≤ 0 by linarith)]
    linarith

theorem iterate (q f g : ℕ → ℝ) (positive : ∀ i, 0 < q i)
    (mono : Monotone q) (start : g 0=2*q 0)
    (truth : ∀ i, q i/4 ≤ f i ∧ f i ≤ 16*q i)
    (step : ∀ i, q i/32 ≤ g i → g i ≤ 17*q i →
        |f (i+1)-g (i+1)| ≤ |f i-g i|/64)
    (n : ℕ) : |f n-g n| ≤ 14*q 0/64^n ∧ q n/32 ≤ g n ∧ g n ≤ 17*q n := by
  induction n with
  | zero =>
    rw [start,pow_zero,div_one,abs_le]
    obtain ⟨a,b⟩ := truth 0
    constructor
    · constructor <;> linarith [positive 0]
    · constructor <;> linarith [positive 0]
  | succ n ih =>
    have a := step n ih.2.1 ih.2.2
    have b : |f (n+1)-g (n+1)| ≤ 14*q 0/64^(n+1) := by
      rw [pow_succ,← div_div]
      exact a.trans (by gcongr;exact ih.1)
    have r : 1 ≤ (64:ℝ)^n := one_le_pow₀ (by norm_num)
    have w := (div_le_self (by have := positive 0; positivity : 0 ≤ 14*q 0) r)
    have h := mono (Nat.zero_le (n+1))
    obtain ⟨c,d⟩ := truth (n+1)
    have k := ih.1.trans w
    have e := abs_le.mp (a.trans (div_le_div_of_nonneg_right k (by norm_num)))
    exact ⟨b,by linarith [e.1,e.2],by linarith [e.1,e.2]⟩

#print axioms compare
#print axioms iterate
end
end Periodic.PairForce
