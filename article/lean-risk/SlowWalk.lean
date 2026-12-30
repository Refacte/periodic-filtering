import PoleGram
namespace Periodic.SlowWalk
noncomputable section
set_option maxHeartbeats 2400000

theorem normalize {p q z w : ℝ} (hp : 0 < p) (hq : 0 < q)
    (density : 0.998*q ≤ p) (growth : 1.025*|z| < |w|) :
    1.02*(|z|/p) < |w|/q := by
  rw [← mul_div_assoc,div_lt_div_iff₀ hp hq]
  linarith only [mul_le_mul_of_nonneg_right density (abs_nonneg z),
    mul_lt_mul_of_pos_right growth hp,mul_nonneg (abs_nonneg z) hq.le]

theorem horizon : 1 < (1.02:ℝ)^330 * 0.0015 := by
  have a : (1.218:ℝ) ≤ 1.02^10 := by norm_num
  have b := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1.218) a 33
  rw [← pow_mul] at b
  have c : 1 < (1.218:ℝ)^33 * 0.0015 := by norm_num
  exact c.trans_le (mul_le_mul_of_nonneg_right b (by norm_num))

/-- Index zero corresponds to s+3, so j=330 begins the tested range. -/
theorem settle (f : ℕ → ℝ) (bound : ∀ j, f j ≤ 1)
    (force : ∀ j, 0 < j → 0.0015 ≤ f j →
      1.02*f j < f (j-1) ∨ 1.02*f j < f (j+1))
    (j : ℕ) (hj : 330 ≤ j) : f j < 0.0015 := by
  by_contra! w
  have walk (k : ℕ) (hk : k ≤ 330) :
      ∃ i : ℕ, j ≤ i+k ∧ (1.02:ℝ)^k * 0.0015 ≤ f i := by
    induction k with
    | zero => exact ⟨j,by omega,by simpa using w⟩
    | succ k ih =>
      obtain ⟨i,hi,he⟩ := ih (by omega)
      have h1 : (1:ℝ) ≤ 1.02^k := one_le_pow₀ (by norm_num)
      rcases force i (by omega) (by linarith only [he,h1]) with a|a
      · exact ⟨i-1,by omega,by rw [pow_succ]; linarith only [he,a]⟩
      · exact ⟨i+1,by omega,by rw [pow_succ]; linarith only [he,a]⟩
  obtain ⟨i,_,he⟩ := walk 330 le_rfl
  exact horizon.not_ge (he.trans (bound i))

theorem mismatch {μ p E s P : ℝ} (hp : 0 < p) (hs : 0 < s) (hP : 0 < P)
    (lower : 0.997*s*P ≤ p) (small : 10^12*E ≤ s*P) (cubic : p*μ^3 ≤ 8*E) :
    μ < 0.001 := by
  by_contra! a
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.001) a 3) hp.le
  linarith only [w,small,cubic,lower,mul_pos hs hP]

#print axioms normalize
#print axioms horizon
#print axioms settle
#print axioms mismatch
end
end Periodic.SlowWalk
