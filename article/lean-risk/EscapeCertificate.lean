import EscapeInverse
import EscapeContinuity
namespace Periodic.EscapeCertificate
open EscapeLimit EscapeContinuity EscapeInverse
noncomputable section
set_option maxHeartbeats 900000
variable {a b c p v W d t : ℝ}

theorem strict : StrictMonoOn G (Set.Ici 0) := by
  intro x hx y _ hxy
  rcases (Set.mem_Ici.mp hx).eq_or_lt with h|h
  · subst x
    rw [zero]
    exact pos hxy
  apply sub_pos.mp
  have h1 := Real.log_pos ((one_lt_div h).mpr hxy)
  have h2 := lt_min (pos h) zero_lt_one
  exact lt_of_lt_of_le (by positivity) (slope h hxy.le)

theorem inverse_unique (ht : 0 ≤ t) : ∃! x : ℝ, 0 ≤ x ∧ G x = t := by
  obtain ⟨x,hx,he⟩ := onto ht
  exact ⟨x, ⟨hx,he⟩, fun y hy => strict.injOn hy.1 hx (hy.2.trans he.symm)⟩

/-- Algebraic consequence of the logarithmic slope. The scale p may be
    any nonnegative real number. -/
theorem scaled_secant (ha : 0 < a) (hab : a ≤ b) (hp : 0 ≤ p)
    (hc : 0 ≤ c) (hcp : c ≤ p) (hca : c ≤ p * G a) :
    c * (b-a) ≤ 4 * (p*G b - p*G a) * b := by
  have hb := ha.trans_le hab
  have hl : 0 ≤ Real.log (b/a) := Real.log_nonneg ((one_le_div ha).mpr hab)
  have hmin : c ≤ p * min (G a) 1 := by
    rw [mul_min_of_nonneg _ _ hp, mul_one]
    exact le_min hca hcp
  have hlog : 1 - a/b ≤ Real.log (b/a) := by
    simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  have h : c*(1-a/b) ≤ 4 * (p*G b - p*G a) := by
    calc
      _ ≤ c * Real.log (b/a) := mul_le_mul_of_nonneg_left hlog hc
      _ ≤ p * min (G a) 1 * Real.log (b/a) := mul_le_mul_of_nonneg_right hmin hl
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (slope ha hab) hp]
  convert mul_le_mul_of_nonneg_right h hb.le using 1
  field_simp

theorem upper (hp : 1 ≤ p) (ha : 1 ≤ a) (hW : 0 < W) (hT : p*G W = a)
    (hd : 0 ≤ d) (hsmall : d ≤ 1/128) (hv : p*G v ≤ a + 12*d) :
    v ≤ (1+96*d)*W := by
  by_cases h : v ≤ W
  · exact h.trans (by nlinarith)
  have hwv := le_of_not_ge h
  have hp0 : 0 ≤ p := by linarith
  have hs := scaled_secant hW hwv hp0 zero_le_one hp (by rw [hT]; exact ha)
  have hv0 := hW.trans_le hwv
  have hm : (1-48*d)*v ≤ W := by
    rw [hT] at hs
    linarith only [hs, mul_le_mul_of_nonneg_right hv hv0.le]
  have hr : 1 ≤ (1+96*d)*(1-48*d) := by nlinarith
  calc
    v ≤ (1+96*d)*(1-48*d)*v := le_mul_of_one_le_left hv0.le hr
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem lower (hp : 1 ≤ p) (ha : 1 ≤ a) (hW : 0 < W) (hT : p*G W = a)
    (hd : 0 ≤ d) (hsmall : d ≤ 1/128) (hv0 : 0 < v) (hv : a - 12*d ≤ p*G v) :
    (1-96*d)*W ≤ v := by
  by_cases h : W ≤ v
  · exact le_trans (by nlinarith) h
  have hs := scaled_secant (c := 1/2) hv0 (le_of_not_ge h)
    (by linarith : 0 ≤ p) (by norm_num) (by linarith) (by linarith)
  rw [hT] at hs
  linarith only [hs, mul_le_mul_of_nonneg_right hv hW.le]

/-- A two-sided stopping certificate for an inexact comparison with the target. -/
theorem stop (hp : 1 ≤ p) (ha : 1 ≤ a) (hW : 0 < W) (hT : p*G W = a)
    (hd : 0 ≤ d) (hsmall : d ≤ 1/128) (hv0 : 0 < v) (hv : |p*G v-a| ≤ 12*d) :
    (1-96*d)*W ≤ v ∧ v ≤ (1+96*d)*W := by
  obtain ⟨h1,h2⟩ := abs_le.mp hv
  exact ⟨lower hp ha hW hT hd hsmall hv0 (by linarith),
    upper hp ha hW hT hd hsmall (by linarith)⟩

#print axioms strict
#print axioms inverse_unique
#print axioms scaled_secant
#print axioms upper
#print axioms lower
#print axioms stop
end
end Periodic.EscapeCertificate

