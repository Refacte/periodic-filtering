import PoleLoss
namespace Periodic.PoleEnd
noncomputable section
open PoleLoss
set_option maxHeartbeats 2200000
variable {a b t e d Z r s x y z m Q v : ℝ}

/-- Retain the previous endpoint contribution in the root identity. -/
theorem previous (hv : 0 < v) (hp : 0 ≤ Q) (hz : 0 < z)
    (root : v*(m-v*Q) + (1-v)*(-y) ≤ v*x)
    (tap : x ≤ m+Q/2+2*y-z) : max 0 (-y) ≤ v*Q := by
  apply max_le (by positivity)
  apply (mul_le_mul_iff_right₀ (show 0 < 1+v by positivity)).mp
  linarith only [root,mul_le_mul_of_nonneg_left tap hv.le,mul_nonneg hv.le hp,
    mul_nonneg hv.le hz.le]

theorem arc (h : Block a b t e Z d) (hz : Z ≤ 0.0003) :
    e < 0.188 ∧ right t e + d < 0.342 := by
  have hc : 1-right a b < 0.03465 := by
    by_contra! bad
    linarith only [pow_le_pow_left₀ (by norm_num) bad 2,(transfer h.prev).2.1,h.first,hz]
  have leftSmall : left t e < 0.03525 := by linarith only [h.second,h.sub,hz,hc]
  have he : e < 0.188 := by
    by_contra! bad
    linarith only [pow_le_pow_left₀ (by norm_num) bad 2,(transfer h.cur).2.2,leftSmall]
  have ht : t < 0.018 := by
    by_contra! bad
    unfold left at leftSmall
    have hr : 0 ≤ 1-t := by linarith only [h.cur.sum,h.cur.term]
    linarith only [pow_le_pow_left₀ hr (sub_le_sub_left bad 1) 2,sq_nonneg e,leftSmall]
  refine ⟨he,?_⟩
  unfold right
  linarith only [pow_le_pow_left₀ h.cur.init ht.le 2,hz,h.sub,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-0.188) (sub_le_sub_left he.le 1) 2]

theorem height (h : Arcs r s) (hs : right t e + d < 0.342)
    (next : 1-left r s ≤ right t e + d + 0.0017)
    (curv : 0 < r → 1.98*r*(1-s) ≤ 2*z) : 0.22 < z := by
  have hr : 0.335 < r := by
    by_contra! bad
    unfold left at next
    linarith only [next,hs,pow_le_pow_left₀ h.term h.cap 2,
     pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1-0.335) (sub_le_sub_left bad 1) 2]
  have hl := mul_le_mul hr.le (sub_le_sub_left h.cap 1) (by norm_num) h.init
  linarith only [hl,curv (by linarith only [hr])]

theorem lower (h : Block a b t e Z d) (k : Arcs r s)
    (next : 1-left r s ≤ right t e+d+0.0017)
    (curv : 0 < r → 1.98*r*(1-s) ≤ 2*z)
    (tap : x ≤ m+2.1/2+2*y-z)
    (prev : y < 0 → b = 0 ∧ 0 < 1-a ∧
      (1-a ≤ 0.018 → (1-a)*(m-(1-a)*2.1) + a*(-y) ≤ (1-a)*x))
    (root : 0 < z → (1-e)*z ≤ e*((1-e)*2.1/2 + max 0 (-y))) :
    0.0003 < Z := by
  by_contra! hz
  obtain ⟨he,hs⟩ := arc h hz
  have xl := height k hs next curv
  have xp : 0 < z := by linarith
  have hy : max 0 (-y) ≤ 0.018*2.1 := by
    rcases le_or_gt 0 y with u|u
    · exact max_le (by norm_num) (by linarith)
    obtain ⟨hb,hv,hh⟩ := prev u
    have eq := h.first
    unfold left at eq
    rw [hb] at eq
    have ha : 1-a ≤ 0.018 := by
      by_contra! bad
      linarith only [eq,hz,pow_le_pow_left₀ (by norm_num) bad.le 2]
    have hu := previous hv (by norm_num : (0:ℝ) ≤ 2.1) xp (by
      rw [show 1-(1-a) = a by ring]
      exact hh ha) tap
    exact hu.trans (by linarith only [ha])
  have hi : 0 < 1-e := by linarith
  linarith only [root xp,mul_le_mul_of_nonneg_left hy h.cur.term,
    mul_le_mul_of_nonneg_left xl.le hi.le,
    mul_le_mul_of_nonneg_right he.le hi.le,he]

theorem last (hv : 0.0003 ≤ v+d) (hu : v ≤ 4.3/2^14) : (1/2:ℝ)^16 < d := by
  linarith only [hv,hu]

#print axioms previous
#print axioms arc
#print axioms height
#print axioms lower
#print axioms last
end
end Periodic.PoleEnd
