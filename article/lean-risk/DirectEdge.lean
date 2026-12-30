import DirectRow
namespace Periodic.DirectEdge
noncomputable section
open Set Physical PoleLoss DirectRow PeakBridge PeakHeight
set_option maxHeartbeats 3200000

/-- Local estimates on the density alone, at distance 2m+2 from
the final requested knot. -/
structure Drop {N : ℕ} (p : Cells) (g : Grid N) (m i : ℕ) : Prop where
  m₀ : R (p i) = mu g (2*m+2)
  m₁ : R (p (i+1)) = mu g (2*m+1)
  m₂ : R (p (i+2)) = mu g (2*m)
  low : m = 0 → ∀ u ∈ Ioo (0:ℝ) 1, 1.98 ≤ p (i+1) u
  high : 0 < m → ∀ l : ℕ, 62 ≤ l → PolePower.F (2*m+1)-PolePower.F (2*m) = (l:ℤ) →
    p (i+1) 1 ≤ 9*(l:ℝ)^2*R (p (i+2))
  half : 0 < m → 0.98*R (p (i+1)) ≤ DirectMoment.part (p (i+1)) (1/2)

variable {p : Cells} {x d t e : Seq} {i m N : ℕ} {g : Grid N}
    (w : Row p x d t e) (a : Drop p g m i)
include w a

theorem ratios :
    ratio g (2*m+2) = R (p (i+1))/R (p i) ∧
    ratio g (2*m+1)*ratio g (2*m+2) = R (p (i+2))/R (p i) := by
  have h := mass w (i+1)
  unfold ratio
  rw [Nat.add_sub_cancel,show 2*m+2-1=2*m+1 by omega,← a.m₀,← a.m₁,← a.m₂]
  exact ⟨rfl,div_mul_div_cancel₀ h.ne'⟩

theorem cap : Ceiling g m (x (i+1)/R (p i)) := by
  obtain ⟨hl,hr⟩ := DirectEdge.ratios w a
  have hg := mass w i
  constructor
  · intro _
    rw [hl,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (DirectRow.high w _).2 hg.le
  intro u l g₁ g₂
  rw [mul_assoc (9*(l:ℝ)^2/2),hr,hl,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ hg.le
  linarith only [(DirectRow.high w (i+1)).1,a.high u l g₁ g₂]

theorem floorBound : Bottom g m (t (i+1)) (e (i+1)) (x (i+1)/R (p i)) := by
  have hg := mass w i
  constructor
  · intro h r
    rw [← a.m₀,div_mul_cancel₀ _ hg.ne']
    linarith only [bend w (i+1) (a.low h) r]
  intro h r
  obtain ⟨hl,hr⟩ := DirectEdge.ratios w a
  rw [hr,hl,← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ hg.le
  have z := DirectRoot.midpoint (w.cont (i+1)) (nonneg w _) (w.middle (i+1) r)
  linarith only [a.half h,z,(DirectRow.high w (i+2)).2]

#print axioms ratios
#print axioms cap
#print axioms floorBound
end
end Periodic.DirectEdge
