import Offset
namespace Periodic.OffsetFirst
noncomputable section
open Taper
set_option maxHeartbeats 1600000

theorem shape_eq {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : cut x = shape x := by
  rw [cut,level,max_eq_right h.1,min_eq_right h.2]

theorem cut_product {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    cut (x*y) ≤ cut x * cut y := by
  have hxy : x*y ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hx.1 hy.1,mul_le_one₀ hx.2 hy.1 hy.2⟩
  rw [shape_eq hx,shape_eq hy,shape_eq hxy,shape,shape,shape,mul_pow,mul_mul_mul_comm (x^4) (factor (1-x)) (y^4)]
  let u := 1-x
  let v := 1-y
  have hu : 0 ≤ u := sub_nonneg.mpr hx.2
  have hv : 0 ≤ v := sub_nonneg.mpr hy.2
  have e : factor (1-x)*factor (1-y) - factor (1-x*y) =
      70*u*v*(2*u^2+2*v^2+3*u*v+2*u^2*v+2*u*v^2+6*u^2*v^2) := by
    unfold u v factor
    ring
  have p : factor (1-x*y) ≤ factor (1-x)*factor (1-y) := by
    apply sub_nonneg.mp
    rw [e]
    positivity
  exact mul_le_mul_of_nonneg_left p (by positivity)

theorem moment : (∫ t in (0:ℝ)..1, (1-t)*shape t) = 5/36 := by
  let F := fun x : ℝ => 7*x^5-119/6*x^6+22*x^7-45/4*x^8+20/9*x^9
  have hd (x : ℝ) : HasDerivAt F ((1-x)*shape x) x := by
    have d := hasDerivAt_id' x
    have h := (((d.pow 5).const_mul 7).sub ((d.pow 6).const_mul (119/6))).add
      ((d.pow 7).const_mul 22)
    apply ((h.sub ((d.pow 8).const_mul (45/4))).add ((d.pow 9).const_mul (20/9))).congr_deriv
    rw [septic]
    norm_num
    ring
  have hc : Continuous (fun t : ℝ => (1-t)*shape t) := by unfold shape factor; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  norm_num [F]

theorem first_hat {k a l : ℝ} (hk : 1 ≤ k) (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1/4) :
    mass (density a l k) (4*k) ≤ 5/27 * density a l k (4*k+1) := by
  let p := density a l k
  have hp : Continuous p := density_cont a l k
  have kp : 0 < k := by linarith
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : p (4*k+t) ≤ 4/3*p (4*k+1)*shape t := by
    have he : Real.exp (l*(1-t)) ≤ 4/3 := by
      apply (Real.exp_le_exp.mpr (show l*(1-t) ≤ 1/4 by nlinarith [ht.1])).trans
      apply (Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).trans
      norm_num
    have hc := cut_product (show 1/k ∈ Set.Icc (0:ℝ) 1 from
      ⟨by positivity,(div_le_iff₀ kp).mpr (by linarith)⟩) ht
    rw [show 1/k*t=t/k by ring,shape_eq ht] at hc
    have hb : 0 ≤ a*Real.exp (-(l*(4*k+1))) := by positivity
    have hm := mul_le_mul_of_nonneg_left
      (mul_le_mul he hc (cut_mem _).1 (by norm_num)) hb
    unfold p density
    rw [add_sub_cancel_left,add_sub_cancel_left,
      show -(l*(4*k+t)) = -(l*(4*k+1))+l*(1-t) by ring,Real.exp_add]
    linarith
  have hc : Continuous (fun t : ℝ => t*p (4*k-1+t)+(1-t)*p (4*k+t)) := by fun_prop
  have hg : Continuous (fun t : ℝ => (4/3*p (4*k+1))*((1-t)*shape t)) := by
    unfold shape factor
    fun_prop
  calc
    _ ≤ (∫ t in (0:ℝ)..1, 4/3*p (4*k+1)*((1-t)*shape t)) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)
      intro t ht
      have zero : p (4*k-1+t) = 0 := by
        unfold p density
        rw [before (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) kp.le),mul_zero]
      change t*p (4*k-1+t)+(1-t)*p (4*k+t) ≤ _
      rw [zero,mul_zero,zero_add]
      linarith only [mul_le_mul_of_nonneg_left (h t ht) (sub_nonneg.mpr ht.2)]
    _ = _ := by rw [intervalIntegral.integral_const_mul,moment]; unfold p; ring

/-- No window length removes the strict loss at the very first sample. -/
theorem first {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    {k : ℕ} (hk : 1 ≤ k) :
    heights a l k (4*k+1) < 3/32 * samples a l k (4*k+1) := by
  have hn : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  have hd : 0 < density a l k (4*(k:ℝ)+1) := by
    have h1 : 0 < level (1/(k:ℝ)) := lt_min zero_lt_one (lt_max_of_lt_right (by positivity))
    have h2 := sub_nonneg.mpr (level_mem (1/(k:ℝ))).2
    rw [density,add_sub_cancel_left]
    unfold cut shape factor
    positivity
  have h : heights a l k (4*k+1) ≤ hats a l k (4*k)/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  apply lt_of_le_of_lt h
  unfold hats samples
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hd,first_hat hn ha.le hl hu]

#print axioms shape_eq
#print axioms cut_product
#print axioms moment
#print axioms first_hat
#print axioms first
end
end Periodic.OffsetFirst
