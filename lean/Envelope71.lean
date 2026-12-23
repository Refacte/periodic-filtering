import Rolle71
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/- Analytic global bounds on W via two Jensen gaps.
On the negative ray both the exponential and x²/2 − exp(x) are convex. -/
noncomputable section
namespace FilterRolle
open Real Set

private theorem quadratic : ConvexOn ℝ (Iic (0:ℝ)) (fun x => x^2/2 - exp x) := by
  have hd : deriv (fun x : ℝ => x^2/2 - exp x) = fun x => x - exp x := by
    funext x
    apply HasDerivAt.deriv
    simp only [pow_two]
    convert (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2).sub (Real.hasDerivAt_exp x) using 1
    ring
  apply convexOn_of_deriv2_nonneg' (convex_Iic _)
  · fun_prop
  · rw [hd]
    fun_prop
  · intro x hx
    have h : deriv (fun x : ℝ => x - exp x) x = 1 - exp x :=
      ((hasDerivAt_id' x).sub (Real.hasDerivAt_exp x)).deriv
    change 0 ≤ deriv (deriv (fun x : ℝ => x^2/2 - exp x)) x
    rw [hd, h]
    exact sub_nonneg.mpr (exp_le_one_iff.mpr hx)

private theorem gap {x y a b : ℝ} (hx : x ≤ 0) (hy : y ≤ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    0 ≤ a*exp x + b*exp y - exp (a*x+b*y) ∧
    a*exp x + b*exp y - exp (a*x+b*y) ≤ a*b/2*(x-y)^2 := by
  have h1 := convexOn_exp.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := quadratic.2 (show x ∈ Iic (0:ℝ) from hx) (show y ∈ Iic (0:ℝ) from hy)
    ha hb hab
  simp only [smul_eq_mul] at h1 h2
  refine ⟨sub_nonneg.mpr h1, ?_⟩
  have hid : a*(x^2/2)+b*(y^2/2)-(a*x+b*y)^2/2 = a*b/2*(x-y)^2 := by
    rw [show b = 1-a by linarith]
    ring
  linarith only [h2, hid]

private def L (r : ℝ) := exp (-2*r) - (1 - 2/√3 + (2/√3)*exp (-√3*r))
private def R (r : ℝ) := exp (-2*r) - (11/6)*exp (-13*r/4) + (5/6)*exp (-19*r/4)

private theorem leftBounds {r : ℝ} (hr : 0 < r) :
    0 ≤ L r ∧ L r ≤ 55/32*r^2 ∧ L r ≤ 1 := by
  have hs : 0 < √3 := by positivity
  have hsq : (√3)^2 = 3 := sq_sqrt (by norm_num)
  have hlo : 1 < √3 := by nlinarith
  have hhi : √3 < 2 := by nlinarith
  have hpos : 0 < √3/2 := by positivity
  have hg := gap (x := 0) (y := -2*r) (a := 1-√3/2) (b := √3/2)
    le_rfl (by linarith) (by linarith) hpos.le (by ring)
  have he : (1-√3/2)*exp 0 + √3/2*exp (-2*r) - exp ((1-√3/2)*0 + √3/2*(-2*r))
      = (√3/2)*L r := by
    rw [exp_zero, show (1-√3/2)*0 + √3/2*(-2*r) = -√3*r by ring]
    unfold L
    field_simp
    ring
  rw [he] at hg
  refine ⟨nonneg_of_mul_nonneg_right hg.1 hpos, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hpos
    apply hg.2.trans
    have hm : 2*(1-√3/2) ≤ 55/32 := by linarith
    calc
      _ = (√3/2)*(2*(1-√3/2)*r^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hm (sq_nonneg r)) hpos.le
  · have hex : exp (-2*r) ≤ exp (-√3*r) := exp_le_exp.mpr (by nlinarith)
    have hk : 1 ≤ 2/√3 := (le_div_iff₀ hs).mpr (by linarith)
    have hq : 2/√3 ≤ 2 := (div_le_iff₀ hs).mpr (by linarith)
    have he' : exp (-√3*r) ≤ (2/√3)*exp (-√3*r) :=
      le_mul_of_one_le_left (exp_pos _).le hk
    unfold L
    linarith only [hex, hq, he']

private theorem rightBounds {r : ℝ} (hr : 0 < r) :
    0 ≤ R r ∧ R r ≤ 55/32*r^2 ∧ R r ≤ 1 := by
  have hg := gap (x := -2*r) (y := -19*r/4) (a := 6/11) (b := 5/11)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show 6/11*(-2*r)+5/11*(-19*r/4) = -13*r/4 by ring] at hg
  unfold R
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hg.1]
  · linarith only [hg.2]
  · have hx : exp (-2*r) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hy : exp (-19*r/4) ≤ exp (-13*r/4) := exp_le_exp.mpr (by linarith)
    linarith only [hx, hy, exp_pos (-13*r/4)]

/-- Both global envelopes required for the all-n lower construction. -/
theorem envelope71 : Envelope := by
  intro z hz
  have hr : 0 < z/3 := by positivity
  have hl := leftBounds hr
  have hu := rightBounds hr
  have hid : W z = (R (z/3) - L (z/3)) / (z/3) := by
    unfold W R L
    ring
  rw [hid, abs_div, abs_of_pos hr]
  constructor
  · rw [div_le_iff₀ hr, abs_le]
    constructor
    · linarith only [hu.1, hl.2.1]
    · linarith only [hu.2.1, hl.1]
  · rw [div_le_iff₀ hr, show 3/z*(z/3) = 1 by field_simp, abs_le]
    constructor
    · linarith only [hu.1, hl.2.2]
    · linarith only [hu.2.2, hl.1]

#print axioms envelope71

end FilterRolle

