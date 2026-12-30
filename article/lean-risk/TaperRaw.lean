import TaperDepth

namespace Periodic.TaperRaw
noncomputable section
open Grid Set MeasureTheory TaperLoss TaperMoment TaperDepth Physical
set_option maxHeartbeats 2400000
variable {N s : ℕ} {p : ℝ → ℝ} {D : ℝ}

theorem left_weight : (∫ t in (0.31:ℝ)..1, (1-t)*t) = 0.128547 := by
  have e : (fun t : ℝ => (1-t)*t) = fun t => t-t^2 := by ext; ring
  have h : Continuous (fun t : ℝ => t^2) := by fun_prop
  rw [e,intervalIntegral.integral_sub (continuous_id'.intervalIntegrable _ _)
    (h.intervalIntegrable _ _),integral_id,integral_pow]
  norm_num

theorem right_weight : (∫ t in (0:ℝ)..1, (1-t)*(1+t)) = 2/3 := by
  have e : (fun t : ℝ => (1-t)*(1+t)) = fun t => 1-t^2 := by ext; ring
  have h : Continuous (fun t : ℝ => t^2) := by fun_prop
  rw [e,intervalIntegral.integral_sub intervalIntegrable_const
    (h.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,integral_pow]
  norm_num

theorem before (hc : ConvexOn ℝ (Icc (0:ℝ) N) p) (hs : s+1 ≤ N)
    (hq : 0 < p s) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    t*(1-p (↑(s+1:ℕ))/p s) ≤ 1-cells p s t/p s := by
  have a : (s:ℝ) ∈ Icc (0:ℝ) N := ⟨Nat.cast_nonneg _,by exact_mod_cast (show s ≤ N by omega)⟩
  have b : (↑(s+1:ℕ):ℝ) ∈ Icc (0:ℝ) N := ⟨Nat.cast_nonneg _,by exact_mod_cast hs⟩
  have h := hc.2 a b (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at h
  rw [show (1-t)*s+t*(↑(s+1:ℕ):ℝ)=s+t by push_cast; ring] at h
  rw [cells]
  field_simp
  linarith only [h]

theorem after (hc : ConvexOn ℝ (Icc (0:ℝ) N) p) (hs : s+1 < N)
    (hq : 0 < p s) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    1-cells p (s+1) t/p s ≤ (1+t)*(1-p (↑(s+1:ℕ))/p s) := by
  have a : (s:ℝ) ∈ Icc (0:ℝ) N := ⟨Nat.cast_nonneg _,by exact_mod_cast (show s ≤ N by omega)⟩
  have b : (↑(s+1:ℕ):ℝ)+t ∈ Icc (0:ℝ) N := by
    refine ⟨add_nonneg (Nat.cast_nonneg _) ht.1,?_⟩
    exact (add_le_add_right ht.2 _).trans (by exact_mod_cast (show s+1+1 ≤ N from hs))
  have h : 0 < 1+t := by linarith [ht.1]
  have v := hc.2 a b (div_nonneg ht.1 h.le) (div_nonneg zero_le_one h.le)
    (show t/(1+t)+1/(1+t)=1 by field_simp;ring)
  simp only [smul_eq_mul] at v
  rw [show t/(1+t)*s+1/(1+t)*((↑(s+1:ℕ):ℝ)+t)=(↑(s+1:ℕ):ℝ) by
    push_cast;field_simp;ring] at v
  rw [cells]
  field_simp at v ⊢
  linarith only [v]

theorem first (hp : Continuous p) (hc : ConvexOn ℝ (Icc (0:ℝ) N) p) (hs : s+1 ≤ N)
    (hq : 0 < p s) :
    0.128547*(1-p (↑(s+1:ℕ))/p s) ≤ strip (cells p s) (p s) := by
  have hw : Continuous (fun t : ℝ => (1-t)*t) := by fun_prop
  have hw' : Continuous (fun t : ℝ => (1-t)*(1-cells p s t/p s)) := by unfold cells;fun_prop
  rw [← left_weight,← intervalIntegral.integral_mul_const,strip]
  apply intervalIntegral.integral_mono_on (by norm_num)
    ((hw.intervalIntegrable _ _).mul_const _) (hw'.intervalIntegrable _ _)
  intro t ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (before hc hs hq t ⟨by linarith [ht.1],ht.2⟩)
    (sub_nonneg.mpr ht.2)

theorem second (hp : Continuous p) (hc : ConvexOn ℝ (Icc (0:ℝ) N) p) (hs : s+1 < N)
    (hq : 0 < p s) :
    loss (cells p (s+1)) (p s) ≤ (2/3)*(1-p (↑(s+1:ℕ))/p s) := by
  have hw : Continuous (fun t : ℝ => (1-t)*(1+t)) := by fun_prop
  have hw' : Continuous (fun t : ℝ => (1-t)*(1-cells p (s+1) t/p s)) := by unfold cells;fun_prop
  rw [← right_weight,← intervalIntegral.integral_mul_const,loss,L]
  apply intervalIntegral.integral_mono_on zero_le_one (hw'.intervalIntegrable _ _)
    ((hw.intervalIntegrable _ _).mul_const _)
  intro t ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (after hc hs hq t ht) (sub_nonneg.mpr ht.2)

theorem protect (hp : Continuous p) (hc : ConvexOn ℝ (Icc (0:ℝ) N) p) (hs : s+1 < N)
    (hq : 0 < p s) (hm : AntitoneOn p (Icc (0:ℝ) N)) : Protected p N s := by
  intro Y hy h
  have h₁ := first hp hc hs.le hq
  have h₂ := second hp hc hs hq
  have h₃ : 0.69 ≤ p (↑(s+1:ℕ))/p s := by linarith only [h₁,h,hy]
  have hn := TaperLoss.nonneg (FiniteDual.continuous_cells hp N s (by omega)) hq
    (high hm (show s < N by omega) s le_rfl (by omega))
  exact ⟨hs,(le_div_iff₀ hq).mp h₃,_,hn,Or.inl ⟨h.le,by linarith only [h₁,h₂,hn]⟩⟩

#print axioms left_weight
#print axioms right_weight
#print axioms before
#print axioms after
#print axioms first
#print axioms second
#print axioms protect
end
end Periodic.TaperRaw
