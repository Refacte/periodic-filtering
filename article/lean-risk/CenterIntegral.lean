import CenterForm
import ClipChord

namespace Periodic.CenterIntegral
noncomputable section
open Set MeasureTheory ClipChord CenterForm
open scoped symmDiff
set_option maxHeartbeats 2400000

variable {l r a b P : ℝ} {Y D W : ℝ → ℝ}

theorem width (p : l ≤ r) (q : a ≤ b) :
    volume.real (Icc l r ∆ Icc a b) = moved l r a b := by
  have f : volume (Icc l r) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have g : volume (Icc a b) ≠ ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have i := measureReal_diff_add_inter (μ:=volume) (s:=Icc l r)
    (measurableSet_Icc (a:=a) (b:=b)) f
  have j := measureReal_diff_add_inter (μ:=volume) (s:=Icc a b)
    (measurableSet_Icc (a:=l) (b:=r)) g
  rw [inter_comm] at j
  rw [measureReal_symmDiff_eq measurableSet_Icc measurableSet_Icc f g]
  have z : volume.real (Icc l r ∩ Icc a b) = max 0 (min r b - max l a) := by
    rw [Icc_inter_Icc, Real.volume_real_Icc, max_comm]
  rw [z, Real.volume_real_Icc_of_le p] at i
  rw [z, Real.volume_real_Icc_of_le q] at j
  unfold moved
  linarith only [i,j]

theorem qc (P l r : ℝ) : Continuous (quad P l r) :=
  continuous_const.mul ((continuous_id'.sub continuous_const).mul
    (continuous_id'.sub continuous_const))

theorem quadratic (P l r a b : ℝ) :
    2*((∫ t in a..b, quad P l r t)-(∫ t in l..r, quad P l r t)) =
      P*lower (r-l) (b-a) (a+b-(l+r)) := by
  let F := fun x : ℝ => P/2*(x^3/3-(l+r)*x^2/2+l*r*x)
  have hd (x : ℝ) : HasDerivAt F (quad P l r x) x := by
    have v := hasDerivAt_id' x
    have u := (((v.pow 3).div_const 3).sub (((v.pow 2).const_mul (l+r)).div_const 2)).add
      (v.const_mul (l*r))
    apply (u.const_mul (P/2)).congr_deriv
    unfold quad
    ring
  have h (u v : ℝ) : (∫ t in u..v, quad P l r t) = F v - F u :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((qc P l r).intervalIntegrable _ _)
  rw [h,h]
  unfold F lower
  ring

theorem covers (x : 0 ≤ l) (y : r ≤ 1) (z : 0 ≤ a) (w : b ≤ 1) :
    Icc l r ∆ Icc a b ⊆ Icc (0:ℝ) 1 := by
  rintro t (e|e)
  · exact ⟨x.trans e.1.1,e.1.2.trans y⟩
  · exact ⟨z.trans e.1.1,e.1.2.trans w⟩

/-- One integrated quadratic comparison, with no ordering conditions between the two intervals. -/
theorem center (c : Continuous Y) (x : 0 ≤ l) (p : l ≤ r) (y : r ≤ 1)
    (z : 0 ≤ a) (q : a ≤ b) (w : b ≤ 1)
    (bound : ∀ t ∈ Icc (0:ℝ) 1, |quad P l r t| ≤ |Y t|) :
    P*lower (r-l) (b-a) (a+b-(l+r)) ≤
      2 * ∫ t in Icc l r ∆ Icc a b, |Y t| := by
  rw [← quadratic P l r a b,intervalIntegral.integral_of_le q,
    intervalIntegral.integral_of_le p,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  have m : MeasurableSet (Icc l r ∆ Icc a b) := measurableSet_Icc.symmDiff measurableSet_Icc
  have u : Integrable ((Icc a b).indicator (quad P l r)) volume :=
    (qc P l r).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have v : Integrable ((Icc l r).indicator (quad P l r)) volume :=
    (qc P l r).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have d : Integrable ((Icc l r ∆ Icc a b).indicator (fun t => |Y t|)) volume :=
    (c.abs.integrableOn_Icc.mono_set (covers x y z w)).integrable_indicator m
  rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc,
    ← integral_indicator m,← integral_sub u v]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply integral_mono (u.sub v) d
  intro t
  rw [Pi.sub_apply]
  by_cases A : t ∈ Icc l r
  · by_cases B : t ∈ Icc a b
    · have e : t ∉ Icc l r ∆ Icc a b := by
        rintro (j|j)
        · exact j.2 B
        · exact j.2 A
      rw [indicator_of_mem A,indicator_of_mem B,indicator_of_notMem e,sub_self]
    have e : t ∈ Icc l r ∆ Icc a b := Or.inl ⟨A,B⟩
    rw [indicator_of_mem A,indicator_of_notMem B,indicator_of_mem e,zero_sub]
    exact (neg_le_abs _).trans (bound t (covers x y z w e))
  by_cases B : t ∈ Icc a b
  · have e : t ∈ Icc l r ∆ Icc a b := Or.inr ⟨B,A⟩
    rw [indicator_of_notMem A,indicator_of_mem B,indicator_of_mem e,sub_zero]
    exact (le_abs_self _).trans (bound t (covers x y z w e))
  have e : t ∉ Icc l r ∆ Icc a b := by
    rintro (j|j)
    · exact A j.1
    · exact B j.1
  rw [indicator_of_notMem A,indicator_of_notMem B,indicator_of_notMem e,sub_zero]

#print axioms width
#print axioms qc
#print axioms quadratic
#print axioms covers
#print axioms center
end
end Periodic.CenterIntegral
