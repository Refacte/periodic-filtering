import LogScale

namespace Periodic.RoundStep
noncomputable section
set_option maxHeartbeats 2200000

/-- With r = sqrt(sD), u the integer approximation to M/r, and M the
binary scale, bound the relative error of the normalized cut direction. -/
theorem reciprocal {u d r M : ℝ} (hd : 2 ≤ d) (hr : 0 < r) (hm : 0 < M)
    (hu : 8*d ≤ u) (lo : u*r ≤ M) (hi : M < (u+1)*r) :
    0 ≤ 1-u*r/M ∧ 1-u*r/M ≤ 1/(8*d) := by
  have pd : 0 < d := by linarith
  constructor
  · exact sub_nonneg.mpr ((div_le_one hm).2 lo)
  · have x := mul_le_mul_of_nonneg_right hu hr.le
    field_simp
    linarith only [lo,x,mul_lt_mul_of_pos_left hi pd]

/-- A point in the retained half-ball with normal coordinate v
and squared transverse radius b. -/
theorem cap {d v b : ℝ} (hd : 2 ≤ d) (hv : -1 ≤ v) (hv' : v ≤ 0)
    (hb : b+v^2 ≤ 1) :
    ((d+1)*v+1)^2+(d^2-1)*b ≤ d^2 := by
  have h1 : 0 ≤ d^2-1 := by nlinarith
  have h2 : 0 ≤ d+1 := by linarith
  have k : v*(v+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv' (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hb h1,
    mul_nonpos_of_nonneg_of_nonpos h2 k]

/-- The exact same retained half-ball is contained after rounding
the centre and inflating the radii by 1+1/(8d²). -/
theorem shifted {d v b e : ℝ} (hd : 2 ≤ d) (hv : -1 ≤ v) (hv' : v ≤ 0)
    (hb : b+v^2 ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1/(8*d)) :
    ((d+1)*v+1-e)^2+(d^2-1)*b ≤ (d*(1+1/(8*d^2)))^2 := by
  have pd : 0 < d := by linarith
  have H : -(d+1)*(-v)+1 ≥ -d := by
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ d+1 by linarith)]
  have k : d*(1+1/(8*d^2)) = d+1/(8*d) := by field_simp
  rw [k]
  have hvv := cap hd hv hv' hb
  apply le_trans _ (pow_le_pow_left₀ (show 0 ≤ d+e by linarith)
    (add_le_add_right he' d) 2)
  linarith only [hvv,mul_le_mul_of_nonneg_right H he]

/-- Rank-one metric step evaluated in a fixed direction. Cauchy in
the old metric gives the hypothesis on the squared cross term z². -/
theorem least {d a z s : ℝ} (hd : 2 ≤ d) (hs : 0 < s) (h : z^2 ≤ a*s) :
    (d/(d+1))^2*a ≤ d^2/(d^2-1) * (a-2*z^2/((d+1)*s)) := by
  have pd : 0 < d := by linarith
  have h1 : 0 < d^2-1 := by nlinarith
  have k : (d/(d+1))^2*a = d^2/(d^2-1) * (a-2*(a*s)/((d+1)*s)) := by
    field_simp
    ring
  rw [k]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (div_le_div_of_nonneg_right (by linarith : 2*z^2 ≤ 2*(a*s)) (by positivity)) a)
    (by positivity)

/-- Worst-case signed support error, leaving a strictly separating cut. -/
theorem cut {f f0 fy u delta eps : ℝ} (he : 0 < eps)
    (gap : f0 + eps/2 < f) (retained : fy ≤ f0 + eps/8)
    (minorant : f - eps/8 + u ≤ fy) (rounding : delta ≤ 3*eps/64) :
    u + delta < 0 := by linarith

#print axioms reciprocal
#print axioms cap
#print axioms shifted
#print axioms least
#print axioms cut
end
end Periodic.RoundStep
