import ArcBoxes

namespace Periodic.ArcEntry
noncomputable section
set_option maxHeartbeats 2200000

variable {t e T E ℓ : ℝ}

/-- At a proposed depression the actual central root product is
strictly larger than the reference product. The two inequalities use
the resulting strict secant comparison and strict balance difference. -/
structure Entry (ℓ t e T E : ℝ) : Prop where
  tl : 0.30 ≤ t
  th : t ≤ 0.325
  el : 0.234 ≤ e
  eh : e ≤ 0.27
  Tl : 0.314 ≤ T
  Th : T ≤ 0.315
  El : 0.248 ≤ E
  Eh : E ≤ 0.249
  l0 : 0 ≤ ℓ
  prod : 0.23621 ≤ T*(1-E)
  secant : T*(1-E)*(3+1.256*ℓ) < t*(1-e)*(3-ℓ*(1+t-e))
  balance : (1-T)^2-E^2 < (1-t)^2-e^2

theorem product (h : Entry ℓ t e T E) : T*(1-E) < t*(1-e) := by
  have hu : 0 < T*(1-E) := by linarith only [h.prod]
  have hv : 0 < t*(1-e) := mul_pos (by linarith only [h.tl]) (by linarith only [h.eh])
  have hd : 0 < 1+t-e := by linarith only [h.tl,h.eh]
  linarith only [h.secant,mul_nonneg hu.le h.l0,mul_nonneg hv.le (mul_nonneg h.l0 hd.le)]

theorem direction (h : Entry ℓ t e T E) : e < E := by
  by_contra! w
  have m : T < t := by
    apply (mul_lt_mul_iff_left₀ (show 0 < 1-e by linarith only [h.eh])).mp
    linarith only [product h,mul_le_mul_of_nonneg_left w (show 0 ≤ T by linarith only [h.Tl])]
  linarith only [h.balance,pow_le_pow_left₀ (show 0 ≤ E by linarith only [h.El]) w 2,
    pow_le_pow_left₀ (show 0 ≤ 1-t by linarith only [h.th]) (sub_le_sub_left m.le 1) 2]

theorem speed (h : Entry ℓ t e T E) :
    -0.43*(E-e) ≤ t-T ∧ t-T ≤ 0.37*(E-e) := by
  have hw := sub_pos.mpr (direction h)
  constructor
  · apply (mul_le_mul_iff_left₀ (show 0 < 1-e by linarith only [h.eh])).mp
    have m : T ≤ 0.43*(1-e) := by linarith only [h.Th,direction h,h.Eh]
    linarith only [product h,mul_le_mul_of_nonneg_right m hw.le]
  · apply (mul_le_mul_iff_left₀ (show 0 < 2-t-T by linarith only [h.th,h.Th])).mp
    have m : E+e ≤ 0.37*(2-t-T) := by linarith only [h.th,h.Th,h.Eh,direction h]
    linarith only [h.balance,mul_le_mul_of_nonneg_right m hw.le]

theorem gap (h : Entry ℓ t e T E) :
    0.30*ℓ < -(e-E) ∧ |t-T| ≤ 0.43*(-(e-E)) := by
  obtain ⟨lo,hi⟩ := speed h
  have hw := sub_pos.mpr (direction h)
  have c : 1.051 ≤ 1+t-e := by linarith only [h.tl,h.Eh,direction h]
  have hv : 0.23621 ≤ t*(1-e) := h.prod.trans (product h).le
  have x := mul_le_mul hv c (by norm_num) (by linarith only [hv])
  have y : (0.23621*(1.256+1.051))*ℓ < 3*(t*(1-e)-T*(1-E)) := by
    linarith only [h.secant,mul_le_mul_of_nonneg_right x h.l0,
      mul_le_mul_of_nonneg_right h.prod h.l0]
  have z : t*(1-e)-T*(1-E) ≤ (0.315+0.37*0.766)*(E-e) := by
    have m := mul_le_mul_of_nonneg_right hi (show 0 ≤ 1-e by linarith only [h.eh])
    linarith only [m,mul_le_mul_of_nonneg_right h.Th hw.le,
      mul_le_mul_of_nonneg_right h.el hw.le]
  refine ⟨by linarith only [y,z,h.l0],?_⟩
  rw [abs_le]
  constructor <;> linarith only [lo,hi,hw]

#print axioms product
#print axioms direction
#print axioms speed
#print axioms gap
end
end Periodic.ArcEntry
