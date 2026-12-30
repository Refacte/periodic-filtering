import PoleGram
namespace Periodic.LagSlow
noncomputable section
set_option maxHeartbeats 2200000

theorem nominal :
    2*(1/20000:ℝ) ≥ 1/(1-1/20000)-1 ∧
    (3/16+1)/25 < (0.05:ℝ) ∧
    (1-1/20000)*1.20 > (1.19:ℝ) ∧
    25/20000 < (0.0015:ℝ) ∧
    (0.0015:ℝ)+(3/16+1)/20000 < 0.002 ∧
    3/32-(0.24:ℝ)*(1-0.24)/2 > 0.002 ∧
    3/32-(0.26:ℝ)*(1-0.26)/2 < -0.002 := by
  norm_num

/-- Index zero is the first inactive site at k+3. -/
theorem settle (f : ℕ → ℝ) (bound : ∀ j, f j ≤ 1)
    (force : ∀ j, 0 < j → 25/20000 ≤ f j →
      1.19*f j < f (j-1) ∨ 1.19*f j < f (j+1))
    (j : ℕ) (hj : 38 ≤ j) : f j < 0.0015 := by
  by_contra! w
  have walk (k : ℕ) (hk : k ≤ 38) :
      ∃ i : ℕ, j ≤ i+k ∧ (1.19:ℝ)^k * 0.0015 ≤ f i := by
    induction k with
    | zero => exact ⟨j,by omega,by simpa using w⟩
    | succ k ih =>
      obtain ⟨i,hi,he⟩ := ih (by omega)
      have h1 : (1:ℝ) ≤ 1.19^k := one_le_pow₀ (by norm_num)
      rcases force i (by omega) (by linarith only [he,h1]) with a|a
      · exact ⟨i-1,by omega,by rw [pow_succ]; nlinarith only [he,a]⟩
      · exact ⟨i+1,by omega,by rw [pow_succ]; nlinarith only [he,a]⟩
  obtain ⟨i,_,he⟩ := walk 38 le_rfl
  have h := he.trans (bound i)
  norm_num at h

theorem mix (i j : ℕ) (P q W : ℝ)
    (hp : 0 ≤ P) (hq : q ≤ P * (1-1/20000)^i) (hw : W ≤ 3*q) :
    (4/5:ℝ)^j * W ≤ 3*P*(1-1/20000)^(i+j) := by
  have hg : (4/5:ℝ)^j ≤ (1-1/20000)^j :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) j
  have h0 : 0 ≤ (1-1/20000:ℝ)^i := pow_nonneg (by norm_num) _
  have h : W ≤ 3*(P*(1-1/20000)^i) := by linarith
  have t := mul_le_mul h hg (by positivity) (by positivity)
  rw [pow_add]
  nlinarith only [t]

#print axioms nominal
#print axioms settle
#print axioms mix
end
end Periodic.LagSlow
