import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter93.Finite
open Set
set_option maxHeartbeats 1200000

/- A support is an active branch split as a smooth part plus a Lipschitz tail.
   All hypotheses concern the same compact rate interval. -/
def Supports (F : ℝ → ℝ) (I : Set ℝ) (M E : ℝ) : Prop :=
  ∀ x ∈ I, ∃ g h : ℝ → ℝ,
    F x = g x + h x ∧ (∀ y ∈ I, F y ≤ g y + h y) ∧
    ConcaveOn ℝ I (fun y => g y - M/2*y^2) ∧
    ∀ y ∈ I, |h y-h x| ≤ E*|y-x|

theorem peelQuadratic {g g₁ g₂ : ℝ → ℝ} {I : Set ℝ} {M : ℝ}
    (hc : Convex ℝ I) (h0 : ContinuousOn g I)
    (h1 : ∀ t ∈ interior I, HasDerivAt g (g₁ t) t)
    (h2 : ∀ t ∈ interior I, HasDerivAt g₁ (g₂ t) t)
    (h3 : ∀ t ∈ interior I, g₂ t ≤ M) :
    ConcaveOn ℝ I (fun t => g t - M/2*t^2) := by
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun t => g₁ t - M*t)
    (f'' := fun t => g₂ t - M) hc (h0.sub (continuousOn_const.mul
      (continuousOn_id.pow 2))) ?_ ?_ ?_
  · intro t ht
    have h : HasDerivAt (fun y : ℝ => M/2*y^2) (M*t) t := by
      convert ((hasDerivAt_id' t).pow 2).const_mul (M/2) using 1
      ring
    exact ((h1 t ht).sub h).hasDerivWithinAt
  · intro t ht
    have h : HasDerivAt (fun y : ℝ => M*y) M t := by
      simpa using (hasDerivAt_id' t).const_mul M
    exact ((h2 t ht).sub h).hasDerivWithinAt
  · exact fun t ht => sub_nonpos.mpr (h3 t ht)

theorem secantShift {g : ℝ → ℝ} {x y : ℝ} (M : ℝ) (hxy : x < y) :
    slope (fun t => g t - M/2*t^2) x y = slope g x y - M/2*(x+y) := by
  have hh := sub_pos.mpr hxy
  rw [slope_def_field, slope_def_field]
  field_simp
  ring

theorem adjacent {F : ℝ → ℝ} {I : Set ℝ} {x y z M E : ℝ}
    (hF : Supports F I M E) (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I)
    (hxy : x < y) (hyz : y < z) :
    slope F y z ≤ slope F x y + M/2*(z-x) + 2*E := by
  obtain ⟨g,h,he,hb,hg,hh⟩ := hF y hy
  have hr : slope F y z ≤ slope g y z + E := by
    have hp := (abs_le.mp (hh z hz)).2
    rw [abs_of_pos (sub_pos.mpr hyz)] at hp
    rw [slope_def_field, slope_def_field]
    have hd := sub_pos.mpr hyz
    field_simp
    linarith [hb z hz]
  have hl : slope g x y ≤ slope F x y + E := by
    have hp := (abs_le.mp (hh x hx)).2
    rw [abs_of_neg (sub_neg.mpr hxy)] at hp
    rw [slope_def_field, slope_def_field]
    have hd := sub_pos.mpr hxy
    field_simp
    linarith [hb x hx]
  have hsec := hg.slope_anti hy (show x ∈ I \ {y} from ⟨hx,hxy.ne⟩)
    (show z ∈ I \ {y} from ⟨hz,hyz.ne'⟩) (hxy.trans hyz).le
  rw [slope_comm _ y x, secantShift M hxy, secantShift M hyz] at hsec
  linarith

/- Across a strict gap we pass through its secant. Two touching
   comparisons cost 4E per envelope, preserving the curvature term. -/
theorem separated {F : ℝ → ℝ} {I : Set ℝ} {a b c d M E : ℝ}
    (hF : Supports F I M E) (hE : 0 ≤ E)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    slope F c d ≤ slope F a b + M/2*((c+d)-(a+b)) + 4*E := by
  rcases hbc.eq_or_lt with he|hlt
  · subst c
    linarith [adjacent hF ha hb hd hab hcd]
  · linarith [adjacent hF ha hb hc hab hlt, adjacent hF hb hc hd hlt hcd]

theorem gapSecant {F₁ F₂ : ℝ → ℝ} {I : Set ℝ} {a b c d M E x y : ℝ}
    (h1 : Supports F₁ I M E) (h2 : Supports F₂ I M E) (hE : 0 ≤ E)
    (ha : a ∈ I) (hb : b ∈ I) (hc : c ∈ I) (hd : d ∈ I)
    (hx : x ∈ I) (hy : y ∈ I)
    (hab : a < b) (hbx : b ≤ x) (hxy : x < y) (hyc : y ≤ c) (hcd : c < d) :
    slope (fun t => F₂ t - F₁ t) x y ≤
      slope F₂ a b - slope F₁ c d + M/2*((c+d)-(a+b)) + 8*E := by
  have hleft := separated h2 hE ha hb hx hy hab hbx hxy
  have hright := separated h1 hE hx hy hc hd hxy hyc hcd
  have hsub : slope (fun t => F₂ t - F₁ t) x y = slope F₂ x y - slope F₁ x y := by
    rw [slope_def_field, slope_def_field, slope_def_field]
    ring
  rw [hsub]
  linarith

theorem descending {F₁ F₂ : ℝ → ℝ} {a b c d M E w : ℝ}
    (h1 : Supports F₁ (Icc a d) M E) (h2 : Supports F₂ (Icc a d) M E)
    (hE : 0 ≤ E) (hw : 0 < w) (hab : b-a=w) (hbc : c-b=2*w) (hcd : d-c=w)
    (hbudget : 4*E ≤ 5*M*w)
    (htest : (F₂ b-F₂ a-F₁ d+F₁ c)/w + 8*M*w + 4*E < 0) :
    StrictAntiOn (fun t => F₂ t - F₁ t) (Icc b c) := by
  have ab : a < b := by linarith
  have cd : c < d := by linarith
  have bc : b < c := by linarith
  have ad : a ≤ d := by linarith
  have hsep : slope F₂ a b - slope F₁ c d = (F₂ b-F₂ a-F₁ d+F₁ c)/w := by
    rw [slope_def_field, slope_def_field, hab, hcd]
    ring
  have hsum : c+d-(a+b) = 6*w := by linarith
  intro x hx y hy hxy
  have H := gapSecant h1 h2 hE (left_mem_Icc.mpr ad)
    (show b ∈ Icc a d from ⟨ab.le,by linarith⟩)
    (show c ∈ Icc a d from ⟨by linarith, cd.le⟩) (right_mem_Icc.mpr ad)
    (show x ∈ Icc a d from ⟨ab.le.trans hx.1, hx.2.trans cd.le⟩)
    (show y ∈ Icc a d from ⟨ab.le.trans hy.1, hy.2.trans cd.le⟩)
    ab hx.1 hxy hy.2 cd
  rw [hsep, hsum] at H
  have hneg : slope (fun t => F₂ t - F₁ t) x y < 0 := by linarith
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hxy), zero_mul] at hneg
  exact sub_neg.mp hneg

theorem uniqueCrossing {F : ℝ → ℝ} {b c : ℝ} (hbc : b ≤ c)
    (hc : ContinuousOn F (Icc b c)) (hdec : StrictAntiOn F (Icc b c))
    (hl : 0 < F b) (hr : F c < 0) :
    ∃! x : ℝ, x ∈ Icc b c ∧ F x = 0 := by
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hbc hc (show (0 : ℝ) ∈ Icc (F c) (F b)
    from ⟨hr.le, hl.le⟩)
  exact ⟨x, ⟨hx,he⟩, fun y hy => hdec.injOn hy.1 hx (hy.2.trans he.symm)⟩

/- Exact determinant obstruction, with either sign freely allowed. -/
theorem determinantDefect {a b c d x y z w : ℝ}
    (hz : (a+x)*(b+y)=(c+z)*(d+w)) :
    a*b-c*d = -(b+y)*x-a*y+(d+w)*z+c*w := by
  linear_combination hz

theorem dualSquare (t p a x : ℝ) (hp : 0 < p) :
    2*t*(a*x) - t^2*(a^2/p) ≤ p*x^2 := by
  field_simp
  nlinarith [sq_nonneg (p*x-t*a)]

theorem weightedDual {ι : Type*} {s : Finset ι} {p a x : ι → ℝ}
    (hp : ∀ i ∈ s, 0 < p i) (t : ℝ) :
    2*t*(∑ i ∈ s, a i*x i) - t^2*(∑ i ∈ s, (a i)^2/p i) ≤
      ∑ i ∈ s, p i*(x i)^2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i hi => dualSquare t (p i) (a i) (x i) (hp i hi)

theorem exclusion {ι : Type*} {s : Finset ι} {p a x : ι → ℝ} {D B defect : ℝ}
    (hp : ∀ i ∈ s, 0 < p i) (hb : 0 < B)
    (hdef : defect = ∑ i ∈ s, a i*x i)
    (hen : ∑ i ∈ s, p i*(x i)^2 ≤ D)
    (hcoeff : ∑ i ∈ s, (a i)^2/p i ≤ B)
    (htest : D*B < defect^2) : False := by
  have h := (weightedDual (a := a) hp (defect/B)).trans hen
  rw [← hdef] at h
  have h' : 2*(defect/B)*defect - (defect/B)^2*B ≤ D :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hcoeff (sq_nonneg (defect/B))) _).trans h
  field_simp at h'
  linarith

/- S bounds the quadratic norm in all independent coordinates. The free
   multiplier obeys p_N Δv² ≤ 16 S, so the corresponding dual weight is 16/p_N.
   An energy margin of S remains after the nonlinear loss. -/
theorem projectedLower {ι : Type*} {s : Finset ι} {p a x : ι → ℝ}
    {pN dv v S cost val : ℝ} (hp : ∀ i ∈ s, 0 < p i) (hr : 0 < pN)
    (hen : ∑ i ∈ s, p i*(x i)^2 ≤ S) (hv : pN*v^2 ≤ 16*S)
    (h : val + (∑ i ∈ s, a i*x i) + dv*v + S ≤ cost) :
    val - ((∑ i ∈ s, (a i)^2/p i) + 16*dv^2/pN)/2 ≤ cost := by
  have hx := (weightedDual (a := a) hp (-1)).trans hen
  have hq : -2*(dv*v) - 16*dv^2/pN ≤ S := by
    have h₁ := dualSquare (-1) (pN/16) dv v (by positivity)
    rw [show dv^2/(pN/16) = 16*dv^2/pN by ring] at h₁
    linarith
  linarith

#print axioms peelQuadratic
#print axioms secantShift
#print axioms adjacent
#print axioms separated
#print axioms gapSecant
#print axioms descending
#print axioms uniqueCrossing
#print axioms determinantDefect
#print axioms dualSquare
#print axioms weightedDual
#print axioms exclusion
#print axioms projectedLower

end Filter93.Finite
end
