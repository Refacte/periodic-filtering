import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter77.Taper
set_option maxHeartbeats 500000
def z (b x : ℝ) := Real.exp ((x-b)/16)
def m (b x : ℝ) := (1-z b x)^2

theorem zd (b x : ℝ) : HasDerivAt (z b) (z b x / 16) x := by
  unfold z
  convert (((hasDerivAt_id' x).sub_const b).div_const 16).exp using 1
  ring

theorem md (b x : ℝ) : HasDerivAt (m b) ((z b x^2-z b x)/8) x := by
  unfold m
  convert (((zd b x).const_sub 1).pow 2) using 1
  ring

theorem mdd (b x : ℝ) : HasDerivAt (fun t => (z b t^2-z b t)/8)
    ((2*z b x^2-z b x)/128) x := by
  convert ((((zd b x).pow 2).sub (zd b x)).div_const 8) using 1
  ring

theorem rest (b : ℝ) : m b b = 0 ∧ HasDerivAt (m b) 0 b := by
  have h := md b b
  simp [m,z] at h ⊢
  exact h

theorem curvature {b x g v a : ℝ} (hx : x ≤ b)
    (hg : |g| ≤ 1) (hv : |v| ≤ 2) (ha : |a| ≤ 1) :
    |m b x*a+2*((z b x^2-z b x)/8)*v+((2*z b x^2-z b x)/128)*g| ≤ 1 := by
  have hz : 0 ≤ z b x := (Real.exp_pos _).le
  have ho : z b x ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  generalize he : z b x = t at hz ho ⊢
  have mh : 0 ≤ m b x := sq_nonneg _
  have me : m b x ≤ 1 - t := by
    unfold m
    rw [he]
    nlinarith
  have e : |2*t^2-t| ≤ t := abs_le.mpr (by constructor <;> nlinarith)
  have h1 : |m b x*a| ≤ 1-t := by
    rw [abs_mul,abs_of_nonneg mh]
    nlinarith
  have h2 : |2*((t^2-t)/8)*v| ≤ t/2 := by
    rw [abs_mul,abs_of_nonpos (show 2*((t^2-t)/8) ≤ 0 by nlinarith)]
    nlinarith [mul_nonneg (show 0 ≤ t-t^2 by nlinarith) (show 0 ≤ 2-|v| by linarith)]
  have h3 : |((2*t^2-t)/128)*g| ≤ t/128 := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<128)]
    nlinarith [mul_le_mul_of_nonneg_left hg (abs_nonneg (2*t^2-t))]
  exact le_trans (abs_add_le _ _) (by linarith [abs_add_le (m b x*a) (2*((t^2-t)/8)*v)])

theorem rise {Q P u w : ℝ} (hp : 0 ≤ P) (hq : Q ≤ 1.415*P)
    (hu : 1 ≤ u) (hw : w ≤ 1.001*Q) :
    0.57*u*P ≤ 2*u*P-u*w := by
  nlinarith [mul_nonneg (show 0 ≤ u by linarith) (show 0 ≤ 1.43*P-w by linarith)]

#print axioms zd
#print axioms md
#print axioms mdd
#print axioms rest
#print axioms curvature
#print axioms rise
end Filter77.Taper
end
