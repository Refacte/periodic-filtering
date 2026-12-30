import Tail
namespace Periodic.SignPrice
noncomputable section
open Frame ShapeInt Set Physical
set_option maxHeartbeats 2200000
variable {K : ℝ → ℝ} {u v a b : ℝ}

/-- A sign pattern on one interval forces loss of twice the weight there. -/
theorem negative (hk : Continuous K) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : ∀ t ∈ Ioo a b, K t < 0) :
    L (fun t => sg (K t)) ≤ 1/2 - 2*(b-a) + b^2 - a^2 := by
  have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
  have hi := ShapeInt.integrable hk hw
  have H (r s : ℝ) (hr : r ≤ s) (hs : s ≤ 1) :
      (∫ t in r..s, (1-t)*sg (K t)) ≤ ∫ t in r..s, 1-t := by
    apply intervalIntegral.integral_mono_on hr (hi _ _) (hw.intervalIntegrable _ _)
    intro t ht
    unfold sg
    split <;> linarith [ht.2.trans hs]
  have e := ShapeInt.constant (K:=K) hab (-1) (fun t ht => if_pos (hs t ht)) 1 0
  have r := H _ _ ha (hab.trans hb)
  have s := H _ _ hb le_rfl
  rw [← ShapeInt.one,Local.line_int] at r s
  rw [ShapeInt.one] at e
  rw [Physical.L,← intervalIntegral.integral_add_adjacent_intervals (hi 0 b) (hi b 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b),e]
  linarith only [r,s]

theorem positive (hk : Continuous K) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hs : ∀ t ∈ Ioo a 1, 0 ≤ K t) :
    -1/2+(1-a)^2 ≤ L (fun t => sg (K t)) := by
  have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
  have hi := ShapeInt.integrable hk hw
  have h : (∫ t in (0:ℝ)..a, -(1-t)) ≤ ∫ t in (0:ℝ)..a, (1-t)*sg (K t) := by
    apply intervalIntegral.integral_mono_on ha (hw.neg.intervalIntegrable _ _) (hi _ _)
    intro t ht
    unfold sg
    split <;> linarith [ht.2.trans hu]
  have e := ShapeInt.constant (K:=K) hu 1 (fun t ht => if_neg (not_lt.mpr (hs t ht))) 1 0
  have t := Local.line_int 1 0 0 a
  rw [ShapeInt.one] at t e
  rw [intervalIntegral.integral_neg,t] at h
  rw [Physical.L,← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a 1),e]
  linarith only [h]

theorem start (hk : Continuous K) (ha : 0 ≤ a) (hu : a ≤ 1)
    (hs : ∀ t ∈ Ioo 0 a, K t < 0) :
    R (fun t => sg (K t)) ≤ 1/2-a^2 := by
  have hi := ShapeInt.integrable hk continuous_id'
  have h : (∫ t in a..1, t*sg (K t)) ≤ ∫ t in a..1, t := by
    apply intervalIntegral.integral_mono_on hu (hi _ _) (continuous_id'.intervalIntegrable _ _)
    intro t ht
    unfold sg
    split <;> linarith [ha.trans ht.1]
  have e := ShapeInt.constant (K:=K) ha (-1) (fun t ht => if_pos (hs t ht)) 0 1
  have t := Local.line_int 0 1 a 1
  rw [ShapeInt.two] at t e
  rw [t] at h
  rw [Physical.R,← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a 1),e]
  linarith only [h]

/-- The extreme right sign moment at fixed left moment is attained at one switch. -/
theorem transfer (hk : Continuous K) (ha : 0 ≤ a) (hu : a ≤ 1) :
    |(1-a)*R (fun t => sg (K t)) - a*L (fun t => sg (K t))| ≤
      (a^2+(1-a)^2)/2 := by
  have hw := Local.line_cont (-a) (1-a)
  have hi := ShapeInt.integrable hk hw
  have l : |∫ t in (0:ℝ)..a, Local.line (-a) (1-a) t*sg (K t)| ≤
      -(∫ t in (0:ℝ)..a, Local.line (-a) (1-a) t) := by
    apply abs_le.mpr
    rw [neg_neg,← intervalIntegral.integral_neg]
    constructor
    · apply intervalIntegral.integral_mono_on ha (hw.intervalIntegrable _ _) (hi _ _)
      intro t ht
      unfold Local.line sg
      split <;> linarith [ht.2]
    · apply intervalIntegral.integral_mono_on ha (hi _ _) (hw.neg.intervalIntegrable _ _)
      intro t ht
      unfold Local.line sg
      split <;> linarith [ht.2]
  have r : |∫ t in a..1, Local.line (-a) (1-a) t*sg (K t)| ≤
      ∫ t in a..1, Local.line (-a) (1-a) t := by
    apply abs_le.mpr
    rw [← intervalIntegral.integral_neg]
    constructor
    · apply intervalIntegral.integral_mono_on hu (hw.neg.intervalIntegrable _ _) (hi _ _)
      intro t ht
      unfold Local.line sg
      split <;> linarith [ht.1]
    · apply intervalIntegral.integral_mono_on hu (hi _ _) (hw.intervalIntegrable _ _)
      intro t ht
      unfold Local.line sg
      split <;> linarith [ht.1]
  have E : (∫ t in (0:ℝ)..1, Local.line (-a) (1-a) t * sg (K t)) =
      (1-a)*R (fun t => sg (K t)) - a*L (fun t => sg (K t)) := by
    have hw' : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
    have h : (fun t => Local.line (-a) (1-a) t * sg (K t)) =
        (fun t => (1-a)*(t*sg (K t)) - a*((1-t)*sg (K t))) := by
      ext t
      unfold Local.line
      ring
    rw [h,intervalIntegral.integral_sub
      ((ShapeInt.integrable hk continuous_id' 0 1).const_mul (1-a))
      ((ShapeInt.integrable hk hw' 0 1).const_mul a),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
    rfl
  rw [← E,← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a 1)]
  rw [Local.line_int] at l r
  exact (abs_add_le _ _).trans ((add_le_add l r).trans (by linarith))

#print axioms negative
#print axioms positive
#print axioms start
#print axioms transfer
end
end Periodic.SignPrice

