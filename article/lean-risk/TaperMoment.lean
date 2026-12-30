import Tail

namespace Periodic.TaperMoment
noncomputable section
open Frame ShapeInt Set MeasureTheory Physical
set_option maxHeartbeats 1800000

variable {K p : ℝ → ℝ} {q u v l r : ℝ}

/-- Missing first hat moment on one cell at density scale q. -/
def loss (p : ℝ → ℝ) (q : ℝ) : ℝ := L (fun t => 1-p t/q)

theorem identity (hp : Continuous p) (hq : 0 < q) :
    q * loss p q = q/2 - L p := by
  have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
  have e : (fun t : ℝ => q*((1-t)*(1-p t/q))) =
      (fun t => q*(1-t) - (1-t)*p t) := by
    ext t
    field_simp
  have hw' : Continuous (fun t => (1-t)*p t) := hw.mul hp
  rw [loss,L,L,← intervalIntegral.integral_const_mul,e,
    intervalIntegral.integral_sub ((hw.intervalIntegrable _ _).const_mul q)
      (hw'.intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    ShapeInt.weights.1]
  ring

theorem first_moment (hp : Continuous p) :
    primitive (primitive p) 1 = L p := by
  have h := (slopes hp 0 0).1
  rw [derivative hp] at h
  have e : primitive p 0 = 0 := by simp [primitive]
  linarith only [e,h]

theorem twice (hp : Continuous p) (hu : ∀ t ∈ Ioo (0:ℝ) 1, p t ≤ q)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : primitive (primitive p) t ≤ q*t^2/2 := by
  have h (y : ℝ) (hy : y ∈ Icc (0:ℝ) t) : primitive p y ≤ Local.line 0 q y := by
    have e : (∫ x in (0:ℝ)..y, p x) ≤ ∫ _x in (0:ℝ)..y, q :=
      intervalIntegral.integral_mono_on_of_le_Ioo hy.1 (hp.intervalIntegrable _ _)
        intervalIntegrable_const (fun x hx => hu x ⟨hx.1,hx.2.trans_le (hy.2.trans ht.2)⟩)
    simpa [primitive,Local.line] using e
  have b := intervalIntegral.integral_mono_on ht.1
    ((primitive_cont hp).intervalIntegrable (μ := volume) _ _)
    ((Local.line_cont 0 q).intervalIntegrable _ _) h
  rw [Local.line_int] at b
  unfold primitive at *
  linarith only [b]

/-- A tangent at the left endpoint plus the curvature cap, expressed in
terms of the missing hat moment. Only the present cell enters here. -/
theorem upper (hp : Continuous p) (hq : 0 < q) (hu : ∀ t ∈ Ioo (0:ℝ) 1, p t ≤ q)
    (hx : 0 ≤ u) (hy : v ≤ 0.15*q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    kernel p u v t / q ≤ u/q + (loss p q - 0.35)*t + t^2/2 := by
  rw [kernel,first_moment hp,div_le_iff₀ hq]
  have e : u/q*q = u := div_mul_cancel₀ _ hq.ne'
  linarith only [twice hp hu ht,mul_le_mul_of_nonneg_right hy ht.1,mul_nonneg hx ht.1,
    congrArg (fun y => y*t) (identity hp hq),e]

theorem cap (hk : Continuous K) (_hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r) :
    (∫ t in l..r, (1-t)*sg (K t)) ≤ (r-l)-(r^2-l^2)/2 := by
  have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
  have e : (∫ t in l..r, (1-t)*sg (K t)) ≤ ∫ t in l..r, 1-t := by
    apply intervalIntegral.integral_mono_on hlr (ShapeInt.integrable hk hw _ _)
      (hw.intervalIntegrable _ _)
    intro t ht
    unfold sg
    split <;> linarith [ht.2]
  rw [← ShapeInt.one,Local.line_int] at e
  linarith only [e]

theorem deficit (hk : Continuous K) (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l ≤ r)
    (h : ∀ t ∈ Ioo l r, K t < 0) :
    L (fun t => sg (K t)) ≤ 1/2-2*(r-l)+r^2-l^2 := by
  have a := cap hk (show (0:ℝ) ≤ 0 by norm_num) (hlr.trans hr) hl
  have b := cap hk (hl.trans hlr) le_rfl hr
  have e := ShapeInt.constant (K:=K) hlr (-1) (fun t ht => if_pos (h t ht)) 1 0
  rw [ShapeInt.one] at e
  have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
  have hi := ShapeInt.integrable hk hw
  rw [L,← intervalIntegral.integral_add_adjacent_intervals (hi 0 r) (hi r 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 l) (hi l r),e]
  linarith only [a,b]

#print axioms identity
#print axioms first_moment
#print axioms twice
#print axioms upper
#print axioms cap
#print axioms deficit
end
end Periodic.TaperMoment
