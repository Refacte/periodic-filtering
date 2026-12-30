import Local
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Periodic.Local
noncomputable section

theorem mvt_point {F D : ℝ → ℝ} (hf : Continuous F)
    (hd : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt F (D x) x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1 ∨ t = 1) :
    ∃ y ∈ Set.Ioo (0:ℝ) 1, F t - F 0 = D y*t := by
  have h : (0:ℝ) < t ∧ t ≤ 1 := by
    rcases ht with e|e
    · exact ⟨e.1,e.2.le⟩
    · rw [e];norm_num
  obtain ⟨y,hy,eq⟩ := exists_hasDerivAt_eq_slope F D h.1 hf.continuousOn
    (fun y hy => hd y ⟨hy.1,hy.2.trans_le h.2⟩)
  rw [sub_zero,eq_div_iff h.1.ne'] at eq
  exact ⟨y,⟨hy.1,hy.2.trans_le h.2⟩,eq.symm⟩

theorem slope_variation {W P Q : ℝ → ℝ} (w : Cell W P Q)
    {T : ℝ} (hT : ∀ x ∈ Set.Ioo (0:ℝ) 1, |Q x| ≤ T)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1 ∨ t = 1) :
    |P t - P 0| ≤ T := by
  obtain ⟨y,hy,e⟩ := mvt_point w.slope w.second ht
  have ht' : |t| ≤ 1 := by
    rcases ht with h|h
    · rw [abs_of_pos h.1]; exact h.2.le
    · rw [h,abs_one]
  rw [e,abs_mul]
  exact le_trans (mul_le_of_le_one_right (abs_nonneg _) ht') (hT y hy)

theorem density_line {W P Q : ℝ → ℝ} (w : Cell W P Q)
    {A a T : ℝ} (h₀ : W 0 = A) (h' : P 0 = A*a)
    (hT : ∀ x ∈ Set.Ioo (0:ℝ) 1, |Q x| ≤ T)
    {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1 ∨ t = 1) :
    |W t - A*(1+a*t)| ≤ T := by
  obtain ⟨y,hy,e⟩ := mvt_point w.cont w.first ht
  have ht' : |t| ≤ 1 := by
    rcases ht with h|h
    · rw [abs_of_pos h.1]; exact h.2.le
    · rw [h,abs_one]
  rw [show W t - A*(1+a*t) = (P y-P 0)*t by rw [h'];linarith,abs_mul]
  exact le_trans (mul_le_of_le_one_right (abs_nonneg _) ht')
    (slope_variation w hT (.inl hy))

theorem normalized_slopes {A B a b T : ℝ} (ha : 0 < A) (hu : A*a^2 ≤ T)
    (ht : T ≤ A/131072) (he : |B-A*(1+a)| ≤ T) (hf : |B*b-A*a| ≤ T) :
    A ≤ 2*B ∧ B ≤ 2*A ∧ |a-b| ≤ 8*T/A := by
  have asmall : a^2 ≤ 1/131072 := by
    apply (mul_le_mul_iff_right₀ ha).mp
    linarith
  have small : |a| ≤ 1/8 := by nlinarith [sq_abs a]
  have p := mul_le_mul_of_nonneg_left (abs_le.mp small).1 ha.le
  have q := mul_le_mul_of_nonneg_left (abs_le.mp small).2 ha.le
  have lo : A ≤ 2*B := by linarith [(abs_le.mp he).1]
  have hi : B ≤ 2*A := by linarith [(abs_le.mp he).2]
  refine ⟨lo,hi,?_⟩
  have h₀ : 0 ≤ T := le_trans (abs_nonneg _) he
  have h₁ : |B-A| ≤ T+A*|a| := by
    rw [show B-A = (B-A*(1+a))+A*a by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_pos ha]
    exact add_le_add he le_rfl
  have h₂ := mul_le_mul_of_nonneg_right h₁ (abs_nonneg a)
  rw [add_mul,mul_assoc A,← sq,sq_abs,← abs_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_left small h₀
  have h₄ : B*|a-b| ≤ 4*T := by
    rw [← abs_of_pos (by linarith : 0 < B),← abs_mul,
      show B*(a-b) = (B-A)*a-(B*b-A*a) by ring]
    apply le_trans (abs_sub _ _)
    linarith
  rw [le_div_iff₀ ha]
  linarith [mul_le_mul_of_nonneg_right lo (abs_nonneg (a-b))]

/-- Local estimate at the natural second derivative scale.
The final allowance is a constant times T²/A. -/
theorem density {A B a b T : ℝ} {K D W P Q : ℝ → ℝ}
    (g : Cell K D W) (w : Cell W P Q)
    (ha : 0 < A) (hu : A*a^2 ≤ T) (ht : T ≤ A/131072)
    (h0 : K 0 = 3*A/32) (h1 : K 1 = 3*B/32)
    (w0 : W 0 = A) (w1 : W 1 = B) (p0 : P 0 = A*a) (p1 : P 1 = B*b)
    (hT : ∀ x ∈ Set.Ioo (0:ℝ) 1, |Q x| ≤ T) (u v : ℝ) :
    (phi A u + phi B v)/256 - 19660800*T^2/A ≤
      normCell K u v - normCell K 0 0 - (-a/16)*u + (-b/16)*v ∧
    normCell K u v - normCell K 0 0 - (-a/16)*u + (-b/16)*v ≤
      257*(phi A u + phi B v) + 19660800*T^2/A := by
  have he := density_line w w0 p0 hT (Or.inr rfl)
  have hf := slope_variation w hT (Or.inr rfl)
  rw [w1,mul_one] at he
  rw [p0,p1] at hf
  obtain ⟨lo,hi,hb⟩ := normalized_slopes ha hu ht he hf
  have hτ : a^2 ≤ 8*T/A := by
    rw [le_div_iff₀ ha]
    linarith [le_trans (abs_nonneg _) he]
  have hτ' : 8*T/A ≤ 1/16384 := by rw [div_le_iff₀ ha];linarith
  have hTa : T ≤ A*(8*T/A) := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ ha.ne']
    linarith [le_trans (abs_nonneg _) he]
  have t := regular g ha lo hi hτ hτ' hb h0 h1 (he.trans hTa)
    (fun x hx => (density_line w w0 p0 hT (.inl hx)).trans hTa) u v
  rw [show 307200*A*(8*T/A)^2 = 19660800*T^2/A by field_simp;ring] at t
  exact t

#print axioms mvt_point
#print axioms slope_variation
#print axioms density_line
#print axioms normalized_slopes
#print axioms density
end
end Periodic.Local
