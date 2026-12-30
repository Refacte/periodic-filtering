import EscapeBarrier
import EscapeLimit
import Mathlib.Analysis.Complex.ExponentialBounds
namespace Periodic.EscapeInverse
open EscapeOrbit EscapeBarrier EscapeLimit Filter
noncomputable section
set_option maxHeartbeats 900000
variable {a b : ℝ} {k : ℕ}

theorem log_seven : Real.log 7 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 7), show (2:ℝ) = 1+1 by norm_num,
    Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

theorem capped_hit (ha : 0 < a) (hk : 0 < k) (hy : 4 ≤ yval a k) (hu : yval a k ≤ 12) :
    (2:ℝ)^k * G a ≤ 2 := by
  have hp : 0 < yval a k := by linarith
  have he := (bounds ha.le hk).2
  have h : (yval a k / 2) * (1+(1+a)/(yval a k)^2) ≤ 7 := by
    have hid : (yval a k / 2) * (1+(1+a)/(yval a k)^2) =
        yval a k / 2 + (1+a)/(2*yval a k) := by
      field_simp
    rw [hid]
    have h1 : (1+a)/(2*yval a k) ≤ 1 := (div_le_one (by positivity)).mpr (first_floor a hk)
    linarith
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  linarith only [he, hl, log_seven]

/-- The first crossing either occurs at the first iterate or has height at most twelve. -/
theorem first_hit (ha : 0 < a) :
    ∃ k : ℕ, 4 ≤ yval a k ∧ (2:ℝ)^k * min (G a) 1 ≤ 2 := by
  classical
  have e := hit ha
  have hy := Nat.find_spec e
  refine ⟨Nat.find e, hy, ?_⟩
  have hm : ∀ j < Nat.find e, yval a j < 4 := fun j hj => lt_of_not_ge (Nat.find_min e hj)
  generalize Nat.find e = k at hy hm ⊢
  cases k with
  | zero => norm_num [yval] at hy
  | succ j =>
    by_cases hj : j = 0
    · subst j
      norm_num
    have h1 := hm j (Nat.lt_succ_self j)
    have h2 := first_floor a (Nat.pos_of_ne_zero hj)
    have h3 := (positive ha.le j).1
    have hu : yval a (j+1) ≤ 12 := by
      rw [yval, f]
      nlinarith
    apply le_trans _ (capped_hit ha (Nat.succ_pos j) hy hu)
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)

theorem hit_slope (ha : 0 < a) (hab : a ≤ b) (hy : 4 ≤ yval a k) :
    1/(2:ℝ)^(k+1) * Real.log (b/a) ≤ G b - G a := by
  apply ge_of_tendsto ((tends (ha.le.trans hab)).sub (tends ha.le))
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  exact finite_slope ha hab (fun v hv => hy.trans (ymono ha.le hv.1 k)) hn

/-- Theorem 25, inequality (8) with a stronger constant. -/
theorem slope (ha : 0 < a) (hab : a ≤ b) :
    1/4 * min (G a) 1 * Real.log (b/a) ≤ G b - G a := by
  obtain ⟨k,hy,hm⟩ := first_hit ha
  have hl : 0 ≤ Real.log (b/a) := Real.log_nonneg ((one_le_div ha).mpr hab)
  apply le_trans _ (hit_slope ha hab hy)
  apply mul_le_mul_of_nonneg_right _ hl
  rw [le_div_iff₀ (by positivity), pow_succ]
  linarith only [hm]

theorem original (ha : 0 < a) (hab : a ≤ b) :
    1/8 * min (G a) 1 * Real.log (b/a) ≤ G b - G a := by
  linarith only [slope ha hab, mono (Set.mem_Ici.mpr ha.le)
    (Set.mem_Ici.mpr (ha.le.trans hab)) hab]

#print axioms log_seven
#print axioms capped_hit
#print axioms first_hit
#print axioms hit_slope
#print axioms slope
#print axioms original
end
end Periodic.EscapeInverse

