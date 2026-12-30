import Frame

namespace Periodic.FixedMass
noncomputable section
open Filter Real
open scoped Topology
set_option maxHeartbeats 1700000
variable {δ r C θ : ℝ}

def den (δ r x : ℝ) := (δ*exp x+r-exp (x*δ))/x^2-r*δ/2
def T (δ r C x : ℝ) := (C*r-r*δ/2)/den δ r x
def slow (θ t x : ℝ) := θ/(1-θ)*x*(1-t)/(t*exp x)

theorem scaled_den (hd : δ < 1) (r : ℝ) :
    Tendsto (fun x => den δ r x * (x^2*exp (-x))) atTop (𝓝 δ) := by
  have a := tendsto_exp_neg_atTop_nhds_zero
  have b := a.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hd))
  have c := tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have h := (((tendsto_const_nhds (x:=δ)).add (a.const_mul r)).sub b).sub (c.const_mul (r*δ/2))
  simp only [mul_zero,sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simp only [Function.comp_apply,id_eq,den]
  rw [show -((1-δ)*x) = x*δ + -x by ring,exp_add,exp_neg]
  have hx' := (exp_pos x).ne'
  field_simp

theorem scaled (hd : 0 < δ) (hu : δ < 1) (r C : ℝ) :
    Tendsto (fun x => T δ r C x * exp x / x^2) atTop (𝓝 ((C*r-r*δ/2)/δ)) := by
  have h := (tendsto_const_nhds (x:=C*r-r*δ/2)).div (scaled_den hu r) hd.ne'
  apply h.congr'
  filter_upwards with x
  simp only [Pi.div_apply,T]
  rw [exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem small (hd : 0 < δ) (hu : δ < 1) (r C : ℝ) :
    Tendsto (T δ r C) atTop (𝓝 0) := by
  have h := (scaled hd hu r C).mul (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [exp_neg]
  have hx' := (exp_pos x).ne'
  field_simp

theorem scale_slow (hd : 0 < δ) (hu : δ < 1) (hc : 0 < C*r-r*δ/2) (θ : ℝ) :
    Tendsto (fun x => x * slow θ (T δ r C x) x) atTop
      (𝓝 ((θ/(1-θ))/((C*r-r*δ/2)/δ))) := by
  have h := (((tendsto_const_nhds (x:=(1:ℝ))).sub (small hd hu r C)).const_mul
    (θ/(1-θ))).div (scaled hd hu r C) (div_pos hc hd).ne'
  rw [sub_zero,mul_one] at h
  apply h.congr'
  filter_upwards with x
  rw [Pi.div_apply]
  simp only [slow,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem vanishes (hd : 0 < δ) (hu : δ < 1) (hc : 0 < C*r-r*δ/2) (θ : ℝ) :
    Tendsto (fun x => slow θ (T δ r C x) x) atTop (𝓝 0) := by
  have h := (scale_slow hd hu hc θ).mul (tendsto_inv_atTop_zero (𝕜:=ℝ))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  field_simp

theorem distinct (hd : 0 < δ) (hu : δ < 1) (hc : 0 < C*r-r*δ/2)
    (ht : 0 < θ) (ht' : θ < 1) :
    ∀ᶠ x in atTop, 0 < T δ r C x ∧ T δ r C x < 1 ∧
      0 < slow θ (T δ r C x) x ∧ slow θ (T δ r C x) x < x := by
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (scaled hd hu r C).eventually (Ioi_mem_nhds (div_pos hc hd)),
    (small hd hu r C).eventually (Iio_mem_nhds zero_lt_one),
    (vanishes hd hu hc θ).eventually (Iio_mem_nhds zero_lt_one)] with x h a b c
  have hx : 0 < x := zero_lt_one.trans h
  have e : 0 < T δ r C x := by
    by_contra! u
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg u (exp_pos x).le) (sq_nonneg x))) a
  have t : T δ r C x < 1 := b
  have t' := sub_pos.mpr t
  have u := sub_pos.mpr ht'
  exact ⟨e,t,by unfold slow; positivity,lt_trans c h⟩

theorem normalized (ht : 0 < θ) (ht' : θ < 1) {t x : ℝ}
    (h : 0 < t) (h' : t < 1) (hx : 0 < x) (y : ℝ) :
    ((1-t)*exp (-slow θ t x*y)+t*exp x*exp (-x*y)) /
      ((1-t)/slow θ t x + t*exp x/x) =
      θ*x*exp (-x*y)+(1-θ)*slow θ t x*exp (-slow θ t x*y) := by
  have a := sub_pos.mpr ht'
  have b := sub_pos.mpr h'
  have c := exp_pos x
  have d : (1-t)/slow θ t x + t*exp x/x = t*exp x/(x*θ) := by
    unfold slow
    field_simp
    ring
  rw [d]
  generalize exp (-slow θ t x*y) = s
  unfold slow
  field_simp
  ring

#print axioms scaled_den
#print axioms scaled
#print axioms small
#print axioms scale_slow
#print axioms vanishes
#print axioms distinct
#print axioms normalized
end
end Periodic.FixedMass
