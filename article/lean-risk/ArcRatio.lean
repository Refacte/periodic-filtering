import ArcBoxes

namespace Periodic.ArcRatio
noncomputable section
set_option maxHeartbeats 1800000

variable {t e a b σ ℓ : ℝ}

/-- The common-height comparisons from quadratics and the secant cubic
before division, and the adjacent sign balance. No factor k is assumed. -/
structure Local (σ t e a b : ℝ) : Prop where
  tl : 0 ≤ t
  th : t ≤ 1
  el : 0 ≤ e
  eh : e ≤ 0.27
  al : 0 ≤ a
  ah : a ≤ 1
  bl : 0 ≤ b
  bh : b ≤ 0.27
  sl : 0 ≤ σ
  sh : σ ≤ 0.072
  lower : e*(1-t) ≤ a*(1-b)
  upper : a*(1-b)*(3-σ*(4+a-b)) ≤ e*(1-t)*(3-σ*(2+t-e))
  balance : (1-a)^2=t^2+2*e-e^2+b^2

theorem denom (h : Local σ t e a b) : 2.64 ≤ 3-σ*(4+a-b) := by
  linarith only [mul_le_mul_of_nonneg_left h.ah h.sl,mul_nonneg h.sl h.bl,h.sh]

theorem coarse (h : Local σ t e a b) : a*(1-b) ≤ 1.10*(e*(1-t)) := by
  have m : 3-σ*(2+t-e) ≤ 1.10*(3-σ*(4+a-b)) := by
    linarith only [h.sh,mul_le_mul_of_nonneg_left h.ah h.sl,mul_nonneg h.sl h.bl,
      mul_nonneg h.sl h.tl,mul_le_mul_of_nonneg_left h.eh h.sl]
  have hp : 0 < 3-σ*(4+a-b) := by linarith only [denom h]
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [h.upper,mul_le_mul_of_nonneg_left m (mul_nonneg h.el (sub_nonneg.mpr h.th))]

theorem advance (h : Local σ t e a b) (ht : 0.11 ≤ t ∧ t ≤ 0.365) :
    0.18 < e ∧ 0.11 < a ∧ a < 0.365 := by
  have hu : a*0.73 ≤ 1.10*(e*0.89) := by
    linarith only [coarse h,mul_le_mul_of_nonneg_left h.bh h.al,
      mul_le_mul_of_nonneg_left ht.1 h.el]
  have he : 0.18 < e := by
    by_contra! w
    have ha : 0.758 ≤ 1-a := by linarith only [hu,w]
    have d : 2*e-e^2 ≤ 2*0.18-0.18^2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr w) (show 0 ≤ 2-0.18-e by linarith)]
    linarith only [pow_le_pow_left₀ h.tl ht.2 2,pow_le_pow_left₀ h.bl h.bh 2,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.758) ha 2,d,h.balance]
  refine ⟨he,?_,by linarith only [hu,h.eh]⟩
  linarith only [h.lower,mul_nonneg h.al h.bl,mul_le_mul_of_nonneg_left ht.2 h.el,he]

def factor (t e a b : ℝ) := a*(1-b)/(e*(1-t))

theorem ratio (h : Local σ t e a b) (ht : 0.11 ≤ t ∧ t ≤ 0.365) :
    a*(1-b)=factor t e a b*e*(1-t) ∧ 0 ≤ factor t e a b-1 ∧
    (factor t e a b-1)*(3-σ*(4+a-b)) ≤ σ*(2+a-b-t+e) := by
  have he := (advance h ht).1
  have hp : 0 < e*(1-t) := mul_pos (by linarith) (by linarith [ht.2])
  have eq : factor t e a b * (e*(1-t)) = a*(1-b) := div_mul_cancel₀ _ hp.ne'
  refine ⟨by rw [mul_assoc];exact eq.symm,sub_nonneg.mpr ((le_div_iff₀ hp).mpr ?_),?_⟩
  · simpa only [one_mul] using h.lower
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [h.upper,congrArg (fun z => z*(3-σ*(4+a-b))) eq]

theorem sharpen (h : Local σ t e a b) (ht : 0.11 ≤ t ∧ t ≤ 0.365) (hb : 0.18 ≤ b) :
    factor t e a b-1 ≤ 0.90*σ ∧
      (0.30 ≤ t → e ≤ 0.249 → σ ≤ 0.05 → factor t e a b-1 ≤ 0.77*σ) := by
  have hu := (advance h ht).2.2
  have hm := (ratio h ht).2.2
  have hp : 0 < 3-σ*(4+a-b) := by linarith only [denom h]
  have hδ := mul_le_mul_of_nonneg_left (show 4+a-b ≤ 4.185 by linarith only [hu,hb]) h.sl
  constructor
  · apply (mul_le_mul_iff_left₀ hp).mp
    have q : 2+a-b-t+e ≤ 0.90*(3-σ*(4+a-b)) := by
      linarith only [hu,hb,ht.1,h.eh,hδ,h.sh]
    linarith only [hm,mul_le_mul_of_nonneg_left q h.sl]
  · intro t₀ e₀ σ₀
    apply (mul_le_mul_iff_left₀ hp).mp
    have q : 2+a-b-t+e ≤ 0.77*(3-σ*(4+a-b)) := by
      linarith only [hu,hb,t₀,e₀,hδ,σ₀]
    linarith only [hm,mul_le_mul_of_nonneg_left q h.sl]

#print axioms denom
#print axioms coarse
#print axioms advance
#print axioms ratio
#print axioms sharpen
end
end Periodic.ArcRatio
