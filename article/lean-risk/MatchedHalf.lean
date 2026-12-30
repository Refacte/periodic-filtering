import MatchedSmall
namespace Periodic.MatchedHalf
open MatchedOrbit EscapeOrbit EscapeLimit Real
noncomputable section
set_option maxHeartbeats 1100000
variable {v t : ℝ} {J j : ℕ}

theorem next_step {a b : ℝ} {i : ℕ} (h : a ≤ yval (1/2) i) (ha : 0 ≤ a)
    (hb : b ≤ f (1/2) a) : b ≤ yval (1/2) (i+1) := by
  rw [yval]
  unfold f at hb ⊢
  linarith only [hb, pow_le_pow_left₀ ha h 2]

theorem crossing : 4 ≤ yval (1/2) 7 := by
  have h0 : 0 ≤ yval (1/2) 0 := by simp [yval]
  have h1 : 0.7499 ≤ yval (1/2) 1 := next_step h0 (by norm_num) (by norm_num [f])
  have h2 : 1.0311 ≤ yval (1/2) 2 := next_step h1 (by norm_num) (by norm_num [f])
  have h3 : 1.2815 ≤ yval (1/2) 3 := next_step h2 (by norm_num) (by norm_num [f])
  have h4 : 1.5711 ≤ yval (1/2) 4 := next_step h3 (by norm_num) (by norm_num [f])
  have h5 : 1.9841 ≤ yval (1/2) 5 := next_step h4 (by norm_num) (by norm_num [f])
  have h6 : 2.7183 ≤ yval (1/2) 6 := next_step h5 (by norm_num) (by norm_num [f])
  have h7 : 4.4445 ≤ yval (1/2) 7 := next_step h6 (by norm_num) (by norm_num [f])
  linarith only [h7]

theorem threshold : 2 < (2:ℝ)^9*G (1/2) := by
  have hb := (bounds (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : 0 < (7:ℕ))).1
  have he := log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ yval (1/2) 7 / 2 by linarith only [crossing])
  have hl : 1/2 < log 2 := by linarith [log_two_gt_d9]
  norm_num at hb ⊢
  linarith only [hb,he,hl]

theorem parameter (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hJ : 9 ≤ J)
    (he : G v = t/2^J) : 0 < v ∧ v ≤ 1/2 := by
  have h1 : 0 < G v := by rw [he]; exact div_pos (by linarith) (by positivity)
  have h2 := (eq_div_iff (by positivity : (2:ℝ)^J ≠ 0)).mp he
  constructor
  · exact hv.lt_of_ne (by rintro rfl; rw [EscapeContinuity.zero] at h1; linarith)
  · by_contra! h
    have h3 := mono (show 1/2 ∈ Set.Ici (0:ℝ) by norm_num)
      (Set.mem_Ici.mpr hv) h.le
    have h4 := mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hJ) h3
      (EscapeContinuity.nonneg (by norm_num)) (by positivity)
    exact (not_lt_of_ge ht') (threshold.trans_le (by linarith only [h2,h4]))

theorem first (hv : 0 < v) (hu : v ≤ 1/2) :
    ∃ j : ℕ, 1 ≤ j ∧ (∀ i < j, x v i < 1) ∧ 1 ≤ x v j ∧ x v j ≤ 7/4 := by
  classical
  have h : ∃ j, 1 ≤ x v j := by
    obtain ⟨j,hj⟩ := hit hv
    exact ⟨j, by unfold x; linarith⟩
  have hx := Nat.find_spec h
  have hh : ∀ i < Nat.find h, x v i < 1 := fun _ hi => lt_of_not_ge (Nat.find_min h hi)
  refine ⟨Nat.find h, ?_, hh, hx, ?_⟩
  · by_contra! hn
    rw [show Nat.find h = 0 by omega, init] at hx
    norm_num at hx
  · generalize Nat.find h = j at hh hx ⊢
    cases j with
    | zero => rw [init]; norm_num
    | succ j =>
      have h1 := hh j (by omega)
      have h2 := MatchedOrbit.floor hv.le j
      rw [MatchedOrbit.step]
      nlinarith [mul_nonneg (show 0 ≤ 1+x v j by linarith) (show 0 ≤ 1-x v j by linarith)]

theorem next_range (hv : 0 ≤ v) (hu : v ≤ 1/2) (hz : 1 ≤ x v j) (hz' : x v j ≤ 7/4) :
    5/2 ≤ yval v (j+1) ∧ yval v (j+1) ≤ 145/32 := by
  unfold x at hz hz'
  rw [yval, f]
  constructor <;> nlinarith

#print axioms next_step
#print axioms crossing
#print axioms threshold
#print axioms parameter
#print axioms first
#print axioms next_range
end
end Periodic.MatchedHalf

