import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter81.Seam
set_option maxHeartbeats 900000

def w (r : ℝ) := 2*r-r^2
def z (b x : ℝ) := Real.exp (2*(x-b)/3)
def m (b x : ℝ) := (1-z b x)^2

theorem increment {b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    w (b+x) - w b ≤ w x := by
  unfold w
  nlinarith [mul_nonneg hb hx]

theorem costRange {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) :
    0 ≤ w r ∧ w r ≤ 1 := by
  unfold w
  constructor <;> nlinarith [sq_nonneg (r-1)]

theorem decaySmall {B : ℝ} (hb : 12 ≤ B) :
    0 ≤ w (z B 0) ∧ w (z B 0) ≤ 1/(4*B) := by
  have hp : 0 < B := by linarith
  have hq : 0 ≤ 2*B/3 := by positivity
  have hl := Real.pow_div_factorial_le_exp (2*B/3) hq 4
  norm_num [Nat.factorial] at hl
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8)
    (by linarith : (8:ℝ) ≤ 2*B/3) 3
  have h : 8*B ≤ Real.exp (2*B/3) := by
    nlinarith [mul_le_mul_of_nonneg_right ht hq]
  have he : z B 0 = (Real.exp (2*B/3))⁻¹ := by
    unfold z
    rw [show (2*(0-B)/3) = -(2*B/3) by ring, Real.exp_neg]
  have hu : z B 0 ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hn : 0 ≤ z B 0 := (Real.exp_pos _).le
  refine ⟨(costRange hn hu).1, ?_⟩
  have h1 : 2*z B 0 ≤ 1/(4*B) := by
    rw [he, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by linarith)
  unfold w
  nlinarith [sq_nonneg (z B 0)]

theorem decayOffset {B : ℝ} (hb : 12 ≤ B) :
    4 * Real.exp (-2*(B-1)/3) ≤ 1/(4*B) := by
  have hp : 0 < B := by linarith
  have hq : 0 ≤ 2*(B-1)/3 := by linarith
  have hl := Real.pow_div_factorial_le_exp (2*(B-1)/3) hq 6
  norm_num [Nat.factorial] at hl
  have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22/3)
    (by linarith : (22:ℝ)/3 ≤ 2*(B-1)/3) 5
  have h : 16*B ≤ Real.exp (2*(B-1)/3) := by
    linarith only [hl, hb, show ((22:ℝ)/3)^5*(2*(B-1)/3) ≤ (2*(B-1)/3)^6 by
      rw [show (2*(B-1)/3)^6 = (2*(B-1)/3)^5*(2*(B-1)/3) from pow_succ _ _]
      exact mul_le_mul_of_nonneg_right ht hq]
  rw [show (-2*(B-1)/3) = -(2*(B-1)/3) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by linarith)

theorem zd (b x : ℝ) : HasDerivAt (z b) (2*z b x/3) x := by
  unfold z
  convert ((((hasDerivAt_id' x).sub_const b).const_mul 2).div_const 3).exp using 1
  ring

theorem md (b x : ℝ) : HasDerivAt (m b) (4*(z b x^2-z b x)/3) x := by
  unfold m
  convert (((zd b x).const_sub 1).pow 2) using 1
  ring

theorem mdd (b x : ℝ) : HasDerivAt (fun t => 4*(z b t^2-z b t)/3)
    (8*(2*z b x^2-z b x)/9) x := by
  convert (((((zd b x).pow 2).sub (zd b x)).const_mul 4).div_const 3) using 1
  ring

theorem rest (b : ℝ) : m b b = 0 ∧ HasDerivAt (m b) 0 b := by
  have h := md b b
  simp [m,z] at h ⊢
  exact h

theorem derivativeBudget {r : ℝ} (hr : 0 ≤ r) :
    5/3*(1-r)+2/9*|1-2*r| ≤ 2-r := by
  rcases le_total 0 (1-2*r) with h|h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

theorem curvature {r a v g : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1)
    (ha : |a| ≤ 1) (hv : |v| ≤ 5/8) (hg : |g| ≤ 1/4) :
    |(1-r)^2*a + 2*(4*(r^2-r)/3)*v + (8*(2*r^2-r)/9)*g| ≤ 1 := by
  have h1 : |(1-r)^2*a| ≤ (1-r)^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    simpa using mul_le_mul_of_nonneg_left ha (sq_nonneg (1-r))
  have h2 : |2*(4*(r^2-r)/3)*v| ≤ r*(5/3*(1-r)) := by
    rw [abs_mul,abs_of_nonpos (show 2*(4*(r^2-r)/3) ≤ 0 by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ -(2*(4*(r^2-r)/3)) by nlinarith)]
  have h3 : |(8*(2*r^2-r)/9)*g| ≤ r*(2/9*|1-2*r|) := by
    rw [show 8*(2*r^2-r)/9 = -(8*r/9)*(1-2*r) by ring,
        abs_mul,abs_mul,abs_neg,abs_of_nonneg (show 0 ≤ 8*r/9 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ 8*r/9*|1-2*r| by positivity)]
  refine le_trans (abs_add_le _ _) ?_
  nlinarith [abs_add_le ((1-r)^2*a) (2*(4*(r^2-r)/3)*v),
    mul_le_mul_of_nonneg_left (derivativeBudget hr) hr]

theorem denominator {B : ℝ} (hb : 12 ≤ B) :
    3/(B-1)+4/B ≤ (80/11)/B := by
  have hp : 0 < B := by linarith
  have hq : 0 < B-1 := by linarith
  field_simp
  linarith

theorem clearBudget {R B C NM X d : ℝ} (hb : 12 ≤ B)
    (hc : 0 ≤ C) (hx : 0 ≤ X) (hd : d ≤ 1/(4*B))
    (hl : (1-d)*C+NM-(3/(B-1)+4/B)*X ≤ R) :
    B*(C+NM) ≤ B*R + C/4 + (80/11)*X := by
  have hp : 0 < B := by linarith
  have hq := mul_le_mul_of_nonneg_right (denominator hb) hx
  have hk := mul_le_mul_of_nonneg_right hd hc
  have ht : C+NM ≤ R + (1/(4*B))*C + ((80/11)/B)*X := by linarith
  calc
    _ ≤ B*(R + (1/(4*B))*C + ((80/11)/B)*X) :=
      mul_le_mul_of_nonneg_left ht hp.le
    _ = _ := by field_simp

theorem prefixBudget {R B C NM X : ℝ} (hb : 12 ≤ B) (hr : 0 ≤ R)
    (hm : 0 ≤ NM) (hx : X ≤ 8*R/3)
    (hl : B*(C+NM) ≤ B*R + C/4 + (80/11)*X) :
    C ≤ 3*R := by
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ B-12 by linarith) (show 0 ≤ C-3*R by linarith),
    mul_nonneg (show 0 ≤ B by linarith) hm]

theorem relative {R T B C W NM X d : ℝ} (hb : 12 ≤ B) (hr : 0 < R)
    (hc : 0 ≤ C) (hm : 0 ≤ NM) (hx : 0 ≤ X) (hxr : X ≤ 8*R/3)
    (hd : d ≤ 1/(4*B)) (ht : T = C+W)
    (hw : W ≤ NM+7*X/B)
    (hl : (1-d)*C+NM-(3/(B-1)+4/B)*X ≤ R) :
    T ≤ (1+39/B)*R := by
  have hp : 0 < B := by linarith
  have h := clearBudget hb hc hx hd hl
  have hc' := prefixBudget hb hr.le hm hxr h
  have hw' := (le_div_iff₀ hp).mp (show W-NM ≤ 7*X/B by linarith)
  rw [ht,show (1+39/B)*R = (B*R+39*R)/B by field_simp]
  apply (le_div_iff₀ hp).mpr
  linarith

theorem relative40 {R T B C W NM X d : ℝ} (hb : 12 ≤ B) (hr : 0 < R)
    (hc : 0 ≤ C) (hm : 0 ≤ NM) (hx : 0 ≤ X) (hxr : X ≤ 8*R/3)
    (hd : d ≤ 1/(4*B)) (ht : T = C+W)
    (hw : W ≤ NM+7*X/B)
    (hl : (1-d)*C+NM-(3/(B-1)+4/B)*X ≤ R) :
    T ≤ (1+40/B)*R := by
  have hp : 0 < B := by linarith
  refine (relative hb hr hc hm hx hxr hd ht hw hl).trans ?_
  exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) hr.le

theorem sharpExample {B : ℝ} (hb : 0 < B) :
    (B-2)/32 + 2/21 = (1+22/(21*B))*(B/32) := by
  field_simp
  ring

theorem sharpLower {B x : ℝ} (hb : 0 < B) (h : (B-2)/32+2/21 ≤ x) :
    1+22/(21*B) ≤ x/(B/32) := by
  exact (le_div_iff₀ (by positivity : 0 < B/32)).mpr ((sharpExample hb).symm.le.trans h)

#print axioms increment
#print axioms costRange
#print axioms decaySmall
#print axioms decayOffset
#print axioms zd
#print axioms md
#print axioms mdd
#print axioms rest
#print axioms derivativeBudget
#print axioms curvature
#print axioms denominator
#print axioms clearBudget
#print axioms prefixBudget
#print axioms relative
#print axioms relative40
#print axioms sharpExample
#print axioms sharpLower

end Filter81.Seam
end
