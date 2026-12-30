import LogScale
namespace Periodic.SparseReturn
noncomputable section
set_option maxHeartbeats 2000000

/-- The unit mass left moment basis, times a signed balance defect. -/
theorem repair {u v t r δ θ : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1-2*θ)
    (ht : 0 ≤ t ∧ t ≤ 1) (hr : |r| ≤ δ) (hs : 0 < θ) :
    |(θ*u+2*δ*v-θ*r*(4-6*t))/(θ+2*δ)| ≤ 1 := by
  have hd := (abs_nonneg r).trans hr
  have h : |4-6*t| ≤ 4 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  rw [abs_div,abs_of_pos (show 0 < θ+2*δ by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < θ+2*δ)).2
  refine (abs_sub _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  simp only [abs_mul,abs_of_pos hs,abs_of_nonneg hd,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  have a := mul_le_mul_of_nonneg_left hu hs.le
  have b := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*δ)
  have c := mul_le_mul (mul_le_mul_of_nonneg_left hr hs.le) h (abs_nonneg _) (by positivity)
  linarith only [a,b,c]

theorem cost {D E F U R δ θ : ℝ}
    (hu : 0 ≤ U) (hd : 0 ≤ δ) (ht : 0 < θ) (cap : θ ≤ 1/2)
    (box : 6*U ≤ R*θ) (center : D-E ≤ 2*U)
    (w : θ*D+2*δ*E-4*δ*θ*U ≤ (θ+2*δ)*F) :
    D-F ≤ R*δ := by
  have r : 0 ≤ R := by
    by_contra! h
    linarith [mul_neg_of_neg_of_pos h ht]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < θ+2*δ)
  linarith only [w, mul_le_mul_of_nonneg_left center (by positivity : 0 ≤ 2*δ),
    mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 4*δ*U),
    mul_le_mul_of_nonneg_left box hd, show 0 ≤ 2*R*δ^2 by positivity]

theorem clip {R x v : ℝ} (hx : -R ≤ x ∧ x ≤ R) :
    (max (-R) (min R v)-x)^2 ≤ (v-x)^2 := by
  have hR := hx.1.trans hx.2
  rcases le_total v (-R) with a|a
  · rw [min_eq_right (a.trans hR), max_eq_left a]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr hx.1),
      sq_nonneg (v+R)]
  · rcases le_total v R with z|z
    · rw [min_eq_right z,max_eq_right a]
    · rw [min_eq_left z,max_eq_right hR]
      nlinarith only [mul_nonneg (sub_nonneg.mpr z) (sub_nonneg.mpr hx.2),
        sq_nonneg (v-R)]

theorem step {R x y g η : ℝ} (hx : -R ≤ x ∧ x ≤ R) (hg : |g| ≤ 2) :
    2*η*g*(y-x) ≤ (y-x)^2 - (max (-R) (min R (y-η*g))-x)^2 + 4*η^2 := by
  have h : g^2 ≤ 4 := by
    rw [abs_le] at hg
    nlinarith [hg.1,hg.2]
  linarith only [clip (v:=y-η*g) hx,mul_le_mul_of_nonneg_left h (sq_nonneg η)]

#print axioms repair
#print axioms cost
#print axioms clip
#print axioms step
end
end Periodic.SparseReturn
