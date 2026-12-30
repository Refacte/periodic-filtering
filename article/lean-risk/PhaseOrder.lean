import MatchedGrowth
namespace Periodic.PhaseOrder
noncomputable section
open Real Filter Periodic.CriticalChains Periodic.CriticalLog
set_option maxHeartbeats 1200000
variable {x y : ℝ}

/-- Reversing a positive step increases the reciprocal by a quantity
strictly decreasing in the new height. -/
theorem step (hx : 0 < x) (n : ℕ) :
    2/b x (n+1) = 2/b x n + 2/(2+b x (n+1)) := by
  obtain ⟨_,hp,he⟩ := reverse_step hx n
  rw [← he,F]
  field_simp

theorem reverse (h : x ≤ y) (n : ℕ) : b x n ≤ b y n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [b,b]
    exact sub_le_sub (Real.sqrt_le_sqrt (by linarith)) le_rfl

theorem spread (hx : 0 < x) (h : x ≤ y) (n : ℕ) :
    2/x-2/y ≤ 2/b x n-2/b y n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [step hx,step (hx.trans_le h)]
    have hp := (reverse_step hx n).2.1
    have hr := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (show 0 < 2+b x (n+1) by positivity) (add_le_add_right (reverse h (n+1)) 2)
    linarith

theorem decrease (hx : 0 < x) (h : x ≤ y) (n : ℕ) :
    2/x-2/y ≤ D (b x n)-D (b y n) := by
  have hp := (reverse_step hx n).1
  have hq := (reverse_step (hx.trans_le h) n).1
  unfold D
  rw [abs_of_pos hp,abs_of_pos hq]
  linarith [spread hx h n,log_le_log hp (reverse h n)]

theorem lower (hx : 0 < x) (h : x ≤ y) (hu : y ≤ 4) :
    2/x-2/y ≤ phase x-phase y := by
  have hp : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0 := continuousAt_const
  have a := center_limit hx (h.trans hu) hp
  have c := center_limit (hx.trans_le h) hu hp
  apply ge_of_tendsto (a.sub c)
  filter_upwards with n
  change 2/x-2/y ≤ center x _ n - center y _ n
  unfold center
  linarith only [decrease hx h n]

#print axioms step
#print axioms reverse
#print axioms spread
#print axioms decrease
#print axioms lower
end
end Periodic.PhaseOrder
