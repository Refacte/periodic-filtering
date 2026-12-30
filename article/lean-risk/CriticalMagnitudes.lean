import CriticalChains
namespace Periodic.CriticalMagnitudes
open CriticalChains
noncomputable section
set_option maxHeartbeats 1000000
variable {r x y ε : ℝ} {M : ℕ}

/-- A common compact interval for both magnitudes, including rounded values. -/
def Band (M : ℕ) (x : ℝ) : Prop := 1 ≤ 2*(M:ℝ)*|x| ∧ M*|x| ≤ 5

theorem negative_recip (n : ℕ) : 1 / (-a n) ≤ (n:ℝ)+1 := by
  induction n with
  | zero => norm_num [a]
  | succ n ih =>
    have hn := neg_pos.mpr (left n).2
    have hn' := neg_pos.mpr (left (n+1)).2
    have h : 1/(-a (n+1)) ≤ 1/(-a n) + 1 := by
      rw [div_le_iff₀ hn', div_add_one hn.ne', div_mul_eq_mul_div, le_div_iff₀ hn, a, F]
      nlinarith [mul_nonneg (sq_nonneg (a n)) (show 0 ≤ 1+a n by linarith [(left n).1])]
    rw [Nat.cast_succ]
    linarith

theorem positive_recip (hr : 1/2 ≤ r) (n : ℕ) : 1/b r n ≤ (n:ℝ)+2 := by
  induction n with
  | zero =>
    rw [b, Nat.cast_zero]
    apply (div_le_iff₀ (by linarith : 0 < r)).mpr
    linarith
  | succ n ih =>
    obtain ⟨h1,h2,he⟩ := reverse_step (show 0 < r by linarith) n
    have h : 1/b r (n+1) ≤ 1/b r n + 1 := by
      rw [div_le_iff₀ h2, div_add_one h1.ne', div_mul_eq_mul_div, le_div_iff₀ h1, ← he, F]
      nlinarith [pow_nonneg h2.le 3]
    rw [Nat.cast_succ]
    linarith

theorem exact_left (hM : 2 ≤ M) : 1 ≤ 2*(M:ℝ)*|a M| ∧ M*|a M| ≤ 2 := by
  refine ⟨?_, left_decay M⟩
  rw [abs_of_neg (left M).2]
  have hh := neg_pos.mpr (left M).2
  have h : (2:ℝ) ≤ M := by exact_mod_cast hM
  exact ((div_le_iff₀ hh).mp (negative_recip M)).trans
    (mul_le_mul_of_nonneg_right (by linarith) hh.le)

theorem exact_right (hr : 1/2 ≤ r) (hu : r ≤ 4) (hM : 2 ≤ M) :
    1 ≤ 2*(M:ℝ)*|b r M| ∧ M*|b r M| ≤ 4 := by
  have hr0 : 0 < r := by linarith
  have hp := (reverse_step hr0 M).1
  have h : (2:ℝ) ≤ M := by exact_mod_cast hM
  rw [abs_of_pos hp]
  exact ⟨((div_le_iff₀ hp).mp (positive_recip hr M)).trans
    (mul_le_mul_of_nonneg_right (by linarith) hp.le), right_decay hr0 hu M⟩

theorem negative (hM : 2 ≤ M) (hε : 12*(M:ℝ)^2*ε ≤ 1)
    (hx : x ≤ a M) (hd : a M-x ≤ M*ε) :
    Band M (a M) ∧ Band M x ∧ |x-a M| ≤ M*ε := by
  obtain ⟨hl,hu⟩ := exact_left hM
  refine ⟨⟨hl,by linarith⟩, ?_, ?_⟩
  · unfold Band
    have ha := (left M).2
    rw [abs_of_neg ha] at hl hu
    rw [abs_of_neg (hx.trans_lt ha)]
    constructor
    · linarith only [hl, mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) M)]
    · linarith only [hu, hε, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) M)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hx)]
    linarith

theorem positive (hr : 1/2 ≤ r) (hu : r ≤ 4) (hM : 2 ≤ M) (hε : 12*(M:ℝ)^2*ε ≤ 1)
    (hy : b r M ≤ y) (hd : y ≤ b r M + 12*M*ε) :
    Band M (b r M) ∧ Band M y ∧ |y-b r M| ≤ 12*M*ε := by
  obtain ⟨hl,hu'⟩ := exact_right hr hu hM
  refine ⟨⟨hl,by linarith⟩, ?_, ?_⟩
  · unfold Band
    have hb := (reverse_step (show 0 < r by linarith) M).1
    rw [abs_of_pos hb] at hl hu'
    rw [abs_of_pos (hb.trans_le hy)]
    constructor
    · linarith only [hl, mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α := ℝ) M)]
    · linarith only [hu', hε, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) M)]
  · rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    linarith

#print axioms negative_recip
#print axioms positive_recip
#print axioms exact_left
#print axioms exact_right
#print axioms negative
#print axioms positive
end
end Periodic.CriticalMagnitudes

