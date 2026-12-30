import Frame

/-! Scalar implications for the contrast barrier. The propagation estimates
are explicit hypotheses of the final theorem. -/
namespace Periodic.RateBarrier
noncomputable section
set_option maxHeartbeats 900000

variable {a b H E F δ : ℝ}

theorem small_arc (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 0.3)
    (hs : 1 < a^2+b^2) :
    0.91 < a^2 ∧ 0.95 < a ∧ 0 < (1-a)^2 ∧ (1-a)^2 < 0.0025 ∧
      1-a < b^2/1.95 := by
  have hx : 0.91 < a^2 := by nlinarith
  have hy : 0.95 < a := by nlinarith
  have h : 0 < 1-a := sub_pos.mpr hu
  refine ⟨hx,hy,pow_pos h _,?_,?_⟩
  · nlinarith [mul_pos (sub_pos.mpr hy) h]
  · apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.95)).mpr
    linarith [mul_pos (sub_pos.mpr hy) h]

theorem fraction (hd : 0 ≤ δ) (hu : δ ≤ 1) (hh : H < 0.0025)
    (hs : 2*δ-δ^2 ≤ H) :
    δ ≤ H ∧ 0 < 1-δ ∧ δ/(1-δ) ≤ 0.51*H := by
  have ht : δ ≤ H := by nlinarith
  have h : 0 < 1-δ := by linarith
  refine ⟨ht,h,(div_le_iff₀ h).mpr ?_⟩
  have hz := hd.trans ht
  have h₁ : δ^2 ≤ 0.0025*δ := by nlinarith
  have h₂ : H*δ ≤ 0.0025*H := by nlinarith
  linarith

theorem left_error (hz : 0 ≤ H) (hh : H < 0.0025)
    (he : 0 < E) (h : H*E ≤ 7/4) :
    1.04*H*(H*E)^2 < 0.008 := by
  have hs : (H*E)^2 ≤ (7/4:ℝ)^2 := by
    nlinarith [mul_nonneg hz he.le]
  linarith [mul_le_mul_of_nonneg_left hs hz]

theorem left_step {M y : ℝ} (hm : 0 < M) (hd : 0 ≤ δ) (hu : δ ≤ 1)
    (hh : H < 0.0025) (hs : 2*δ-δ^2 ≤ H) (he : 0 < E) (h : H*E ≤ 7/4)
    (hy : |y| ≤ 1.04*H*(H*E)^2*M) :
    δ/(1-δ)*(M+|y|) ≤ 0.52*H*M := by
  obtain ⟨ht,_,hr⟩ := fraction hd hu hh hs
  have hz := hd.trans ht
  have h' : |y| ≤ 0.008*M :=
    hy.trans (mul_le_mul_of_nonneg_right (left_error hz hh he h).le hm.le)
  calc
    _ ≤ (0.51*H)*(M+0.008*M) := mul_le_mul hr (add_le_add le_rfl h')
          (add_nonneg hm.le (abs_nonneg _)) (by positivity)
    _ ≤ _ := by linarith [mul_nonneg hz hm.le]

theorem left (ha : 0.91 < a^2)
    (hl : H*E ≤ 7/4 → a^2 ≤ 0.52*H*E) : 7/4 < H*E := by
  by_contra! h
  linarith [hl h]

theorem right (hb : 0 < b) (hv : b < 0.3) (hf : 0 < F)
    (hr : 2.3 ≤ F*b → 0.49*F*b ≤ 1+2/(F^2*b)) : F*b < 2.3 := by
  by_contra! h
  have hz : 0 < F^2*b := by positivity
  have h₁ : (2.3:ℝ)^2 ≤ (F*b)^2 := by nlinarith
  have h₂ : 2/(F^2*b) < 0.12 := by
    apply (div_lt_iff₀ hz).mpr
    linarith [mul_lt_mul_of_pos_left hv hz]
  linarith [hr h]

theorem contrast (ha : 0 < a) (hu : a < 1) (hb : 0 < b) (hv : b < 0.3)
    (hs : 1 < a^2+b^2) (he : 0 < E) (hf : 0 < F)
    (hl : (1-a)^2*E ≤ 7/4 → a^2 ≤ 0.52*(1-a)^2*E)
    (hr : 2.3 ≤ F*b → 0.49*F*b ≤ 1+2/(F^2*b)) :
    7/4 < (1-a)^2*E ∧ F*b < 2.3 ∧ 800 < E ∧ 100 < E/F := by
  obtain ⟨ha',_,_,_,hc⟩ := small_arc ha hu hb hv hs
  have hL := left ha' hl
  have hR := right hb hv hf hr
  have hy : 0 < 1-a := sub_pos.mpr hu
  have hsq : ((1-a)*1.95)^2 < (b^2)^2 := pow_lt_pow_left₀
    ((lt_div_iff₀ (by norm_num : (0:ℝ) < 1.95)).mp hc) (by positivity) (by norm_num)
  have ht : 7/4*(1.95:ℝ)^2 < b^4*E := by
    linarith [mul_lt_mul_of_pos_right hsq he]
  refine ⟨hL,hR,?_,(lt_div_iff₀ hf).mpr ?_⟩
  · have h₄ : b^4 < (0.3:ℝ)^4 := pow_lt_pow_left₀ hv hb.le (by norm_num)
    linarith [mul_lt_mul_of_pos_right h₄ he]
  · have h₃ : b^3 < (0.3:ℝ)^3 := pow_lt_pow_left₀ hv hb.le (by norm_num)
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ b^4)
    linarith [mul_lt_mul_of_pos_right hR (pow_pos hb 3)]

#print axioms small_arc
#print axioms fraction
#print axioms left_error
#print axioms left_step
#print axioms left
#print axioms right
#print axioms contrast
end
end Periodic.RateBarrier

