import DirectBank
import DirectInputs

namespace Periodic.DirectPhysical
noncomputable section
open Set Physical DirectBank DirectEdge DirectInputs PeakBridge PeakRecord
set_option maxHeartbeats 3100000

/-- The local representations overlap on a common unit interval.
The pure density estimates below are separate from optimizer contact. -/
structure Bounds (n : ℕ) (p : Cells) : Prop where
  form : ∀ j ≤ 2*(n+1), p j = mixture n j
  prev : ∀ j < 2*(n+1), ∀ u ∈ Icc (0:ℝ) 1, p j u = p (j+1) (u-1)
  slowTail : ∀ u ∈ Ioo (0:ℝ) 1, 1.98 ≤ p (2*n+3) u
  slow : ∀ u ∈ Ioo (0:ℝ) 1, 1.98 ≤ p (2*n+1) u
  total : ∀ i < n, (∫ u in (0:ℝ)..1, p (2*i+2) u) ≤ 9*speed (n-(i+1))*R (p (2*i+2))
  half : ∀ j m, j+(2*m+2)=2*(n+1) → 0 < m →
    0.98*R (p (j+1)) ≤ DirectMoment.part (p (j+1)) (1/2)

variable {n : ℕ} {p : Cells} (a : Bounds n p)
include a
theorem exactMoment {j : ℕ} (hj : j ≤ 2*(n+1)) :
    R (p j) = mu (bank n) (2*(n+1)-j) := by
  rw [a.form j hj,DirectBank.moments hj]

theorem drop {j m : ℕ} (h : j+(2*m+2)=2*(n+1)) : Drop p (bank n) m j := by
  refine ⟨?_,?_,?_,?_,?_,a.half j m h⟩
  · rw [exactMoment a (j:=j) (by omega),show 2*(n+1)-j=2*m+2 by omega]
  · rw [exactMoment a (j:=j+1) (by omega),show 2*(n+1)-(j+1)=2*m+1 by omega]
  · rw [exactMoment a (j:=j+2) (by omega),show 2*(n+1)-(j+2)=2*m by omega]
  · intro u
    rw [show j+1=2*n+1 by omega]
    exact a.slow
  intro hm l _ hl
  let i := (m-1)/2
  have hr : PolePower.F (2*m+1)-PolePower.F (2*m) = (PoleSchedule.rate i:ℤ) := by
    rcases (show m = 2*i+1 ∨ m = 2*i+2 by unfold i;omega) with g|g
    · rw [show 2*m+1=4*i+2+1 by omega,show 2*m=4*i+2+0 by omega,
        PolePower.localValue i 1 (by decide),PolePower.localValue i 0 (by decide)]
      ring
    · rw [show 2*m+1=4*i+2+3 by omega,show 2*m=4*i+2+2 by omega,
        PolePower.localValue i 3 (by decide),PolePower.localValue i 2 (by decide)]
      norm_num
      ring
  rw [a.prev (j+1) (by omega) 1 (right_mem_Icc.mpr zero_le_one),sub_self,
    a.form (j+2) (by omega),show l=PoleSchedule.rate i by omega]
  simpa only [neg_zero] using displaced (n:=n) (j:=j+2) (m:=m-1) (v:=0)
    (by omega) le_rfl (div_nonneg zero_le_one (scale (m-1)).1.le)

theorem data : Data n p := by
  refine ⟨drop a (by omega),fun i hi => drop a (by omega),a.total,?_,?_,a.slowTail⟩
  · intro i hi u hu
    have r := (scale (n-(i+1))).1
    have h : 1 ≤ speed (n-(i+1)) := by
      unfold speed
      exact_mod_cast (show 1 ≤ PoleSchedule.rate ((n-(i+1))/2) by
        have := PoleSchedule.bounds ((n-(i+1))/2);omega)
    have b : 1/speed (n-(i+1)) ≤ 1 := (div_le_iff₀ r).mpr (by linarith)
    rw [a.prev (2*i+1) (by omega) u ⟨by linarith only [b,hu.1],hu.2⟩,
      show u-1 = -(1-u) by ring, a.form (2*i+2) (by omega)]
    exact displaced (n:=n) (j:=2*i+2) (m:=n-(i+1)) (by omega)
      (sub_nonneg.mpr hu.2) (by linarith only [hu.1])
  intro u hu
  rw [a.prev (2*n+1) (by omega) u ⟨by linarith only [hu.1],hu.2⟩,
    show u-1 = -(1-u) by ring,show 2*n+1+1=2*(n+1) by omega,a.form _ le_rfl]
  exact endBound (by linarith only [hu.1])

theorem active {x d t e : Seq} (w : DirectRow.Row p x d t e)
    (hx : x 0 = 0) (hd : d 0 = 0) {D : ℝ}
    (hw : D ≤ RateTransfer.dy (-(4^(n+2)))) {i : ℕ} (hi : i ≤ n) :
    D < d (2*(i+1)) :=
  DirectInputs.active (i:=i) w hx hd (data a) hw hi

#print axioms exactMoment
#print axioms drop
#print axioms data
#print axioms active
end
end Periodic.DirectPhysical
