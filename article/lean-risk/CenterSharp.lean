import CenterIntegral
namespace Periodic.CenterSharp
noncomputable section
open Set MeasureTheory ClipChord CenterIntegral CenterForm
open scoped symmDiff
set_option maxHeartbeats 2400000

theorem cell (P l r : ℝ) :
    Local.Cell (quad P l r) (fun x => P/2*((x-l)+(x-r))) (fun _ => P) := by
  refine ⟨qc _ _ _,continuous_const.mul ((continuous_id'.sub continuous_const).add
    (continuous_id'.sub continuous_const)),?_,?_⟩
  · intro x _
    have v := hasDerivAt_id' x
    exact (((v.sub_const l).mul (v.sub_const r)).const_mul (P/2)).congr_deriv (by ring)
  · intro x _
    have v := hasDerivAt_id' x
    exact (((v.sub_const l).add (v.sub_const r)).const_mul (P/2)).congr_deriv (by ring)

theorem sharp {P l r a b : ℝ} (hp : 0 ≤ P) (p : l ≤ r) (q : a ≤ b) :
    P*lower (r-l) (b-a) (a+b-(l+r)) =
      2 * ∫ t in Icc l r ∆ Icc a b, |quad P l r t| := by
  rw [← quadratic P l r a b,intervalIntegral.integral_of_le q,
    intervalIntegral.integral_of_le p,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc]
  have m : MeasurableSet (Icc l r ∆ Icc a b) := measurableSet_Icc.symmDiff measurableSet_Icc
  have u : Integrable ((Icc a b).indicator (quad P l r)) volume :=
    (qc P l r).integrableOn_Icc.integrable_indicator measurableSet_Icc
  have v : Integrable ((Icc l r).indicator (quad P l r)) volume :=
    (qc P l r).integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc,
    ← integral_indicator m,← integral_sub u v]
  congr 1
  apply congrArg (fun f : ℝ → ℝ => ∫ t, f t)
  funext t
  by_cases A : t ∈ Icc l r
  · by_cases B : t ∈ Icc a b
    · have e : t ∉ Icc l r ∆ Icc a b := by
        rintro (j|j)
        · exact j.2 B
        · exact j.2 A
      rw [indicator_of_mem A,indicator_of_mem B,indicator_of_notMem e,sub_self]
    have e : t ∈ Icc l r ∆ Icc a b := Or.inl ⟨A,B⟩
    rw [indicator_of_mem A,indicator_of_notMem B,indicator_of_mem e,zero_sub]
    exact (abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ P/2)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr A.1) (sub_nonpos.mpr A.2)))).symm
  by_cases B : t ∈ Icc a b
  · have e : t ∈ Icc l r ∆ Icc a b := Or.inr ⟨B,A⟩
    rw [indicator_of_notMem A,indicator_of_mem B,indicator_of_mem e,sub_zero]
    symm
    apply abs_of_nonneg
    apply mul_nonneg (by positivity : 0 ≤ P/2)
    rcases lt_or_ge t l with u'|u'
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr u'.le) (sub_nonpos.mpr (u'.le.trans p))
    exact mul_nonneg (sub_nonneg.mpr u') (sub_nonneg.mpr (le_of_not_ge fun e' => A ⟨u',e'⟩))
  have e : t ∉ Icc l r ∆ Icc a b := by
    rintro (j|j)
    · exact A j.1
    · exact B j.1
  rw [indicator_of_notMem A,indicator_of_notMem B,indicator_of_notMem e,sub_zero]


theorem abut {u : ℝ} (hu : u^3 = 2) :
    1/2 < u/2 ∧ u/2 ≤ 1 ∧
    (u-1)/2*(1/2)*(volume.real (Icc 0 (1/2:ℝ) ∆ Icc (1/2) (u/2)))^2 =
      2 * ∫ t in Icc 0 (1/2:ℝ) ∆ Icc (1/2) (u/2), |quad 1 0 (1/2) t| := by
  have ⟨c,e⟩ := SpanCharge.cubeCap hu
  have t : 1 < u := by
    by_contra! h
    have f := pow_le_pow_left₀ c h 3
    linarith only [hu,f]
  have p : (0:ℝ) ≤ 1/2 := by norm_num
  have q : 1/2 ≤ u/2 := by linarith
  refine ⟨by linarith,by linarith,?_⟩
  rw [width p q, ← sharp zero_le_one p q]
  unfold moved lower
  rw [min_eq_left q,max_eq_right p,sub_self,max_self]
  linarith only [hu]

theorem concentric :
    (1 + 1/2)*(volume.real (Icc 0 (1:ℝ) ∆ Icc (1/4) (3/4)))^2/4 =
      2 * ∫ t in Icc 0 (1:ℝ) ∆ Icc (1/4) (3/4), |quad 1 0 1 t|+|quad 1 (1/4) (3/4) t| := by
  have q : (1/4:ℝ) ≤ 3/4 := by norm_num
  have v := covers (le_refl (0:ℝ)) (le_refl (1:ℝ)) (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (3/4:ℝ) ≤ 1)
  have e := sharp (P:=1) zero_le_one q zero_le_one
  rw [symmDiff_comm] at e
  rw [width zero_le_one q,integral_add ((qc _ _ _).abs.integrableOn_Icc.mono_set v)
    ((qc _ _ _).abs.integrableOn_Icc.mono_set v),mul_add,← sharp zero_le_one zero_le_one q,← e]
  norm_num [moved,lower]

#print axioms cell
#print axioms sharp
#print axioms abut
#print axioms concentric
end
end Periodic.CenterSharp
