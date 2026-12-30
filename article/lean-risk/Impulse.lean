import LagTwo
namespace Periodic.Impulse
noncomputable section
open Horizon Grid Spike LagTwo Filter
open scoped Topology
set_option maxHeartbeats 1800000
variable {R : Path → ℝ} {A V d ε : ℝ}

/-- A fixed ordered pair, differing in coordinate two alone, independent of
the rule and of the record length. -/
theorem bound (hA : 0 ≤ A) (h : 2*A < d) (hd : d ≤ 0.0000003)
    (hr : Reversal.valid p A R V) :
    2*(A+value p (2*A)+(d-2*A)*(P/4)-V) ≤ R (data (2*A) d)-R (-(data (2*A) d)) := by
  have c := RecordLimit.converges HalfLine.density (show 0 ≤ 2*A by positivity)
  have t := (Horizon.vanishes HalfLine.density).div_const 8
  rw [zero_div] at t
  have u := (c.add_const ((d-2*A)*(P/4))).sub t
  rw [sub_zero] at u
  rw [add_assoc A]
  apply le_of_tendsto ((((u.const_add A).sub_const V).const_mul 2))
  filter_upwards [eventually_ge_atTop 4] with n hn
  obtain ⟨f,hf,e,v⟩ := LagTwo.witness hn hA h hd
  have r := Reversal.pair HalfLine.density HalfLine.one hA h.le hr hf
  rw [e] at r
  linarith only [r,v]

theorem action (b : Path) (D d : ℝ) :
    Worst.estimate b (data D d)-Worst.estimate b (-(data D d)) = 2*b 2*(D-d) := by
  have h : (fun i => b i * data D d i) = fun i => if i=2 then b 2*(D-d) else 0 := by
    ext i
    by_cases hi : i = 2 <;> simp [data,hi]
  simp only [Worst.estimate,Pi.neg_apply,mul_neg,tsum_neg,h,tsum_ite_eq]
  ring

theorem linear (hA : 0 ≤ A) (h : 2*A < d) (hd : d ≤ 0.0000003)
    {b : Path} (hr : Reversal.valid p A (Worst.estimate b) (A+value p (2*A)+ε)) :
    b 2 ≤ -(P/4) + ε/(d-2*A) := by
  have e := bound hA h hd hr
  rw [action] at e
  have e' : b 2 - -(P/4) ≤ ε/(d-2*A) := by
    apply (le_div_iff₀ (sub_pos.mpr h)).mpr
    linarith only [e]
  linarith

theorem necessary (hA : 0 ≤ A) (h : 2*A < 0.0000003)
    {b : Path} (hr : Reversal.valid p A (Worst.estimate b) (A+value p (2*A))) :
    b 2 ≤ -(P/4) ∧ b 2 < 0 := by
  have e := linear hA h le_rfl (ε:=0) (b:=b) (by simpa using hr)
  rw [zero_div,add_zero] at e
  exact ⟨e,by linarith only [e,Ppos]⟩

theorem reversal (hA : 0 ≤ A) (h : 2*A < d) (hd : d ≤ 0.0000003)
    (hr : Reversal.valid p A R (A+value p (2*A)+ε))
    (he : ε < (d-2*A)*(P/4)) :
    data (2*A) d ≤ -(data (2*A) d) ∧
      (∀ j, j ≠ 2 → data (2*A) d j = 0) ∧
      R (-(data (2*A) d)) < R (data (2*A) d) := by
  refine ⟨?_,fun j hj => if_neg hj,?_⟩
  · intro j
    rw [Pi.neg_apply]
    unfold data
    split <;> linarith
  · linarith only [bound hA h hd hr,he]


#print axioms bound
#print axioms action
#print axioms linear
#print axioms necessary
#print axioms reversal
end
end Periodic.Impulse

