import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Filter134.Cutoff
noncomputable section
open Set

/-- The constant a here is e times the mesh scale A. -/
def score (a c b d : ℝ) : ℝ := d*b - Real.log d - Real.log a + Real.log c

theorem formula {a c d : ℝ} (ha : 0 < a) (hc : 0 < c) (hd : 0 < d) (b : ℝ) :
    score a c b d = d*b - Real.log (a*d/c) := by
  rw [Real.log_div (mul_pos ha hd).ne' hc.ne', Real.log_mul ha.ne' hd.ne']
  unfold score
  ring

/-- A single supporting line suffices for comparisons at either endpoint. -/
theorem support {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a c b : ℝ) :
    (y-x)*(b-1/x) ≤ score a c b y - score a c b x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hr : (y-x)*(b-1/x) = y*b-x*b-(y/x-1) := by field_simp
  rw [hr]
  unfold score
  linarith

theorem below {a c b D d : ℝ} (hd : 1 ≤ d) (hD : d ≤ D)
    (h1 : score a c b 1 ≤ 0) (h2 : score a c b D ≤ 0) :
    score a c b d ≤ 0 := by
  have hp : 0 < d := lt_of_lt_of_le zero_lt_one hd
  rcases le_total b (1/d) with hl|hr
  · have h := support hp zero_lt_one a c b
    linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hd) (sub_nonpos.mpr hl)]
  · have h := support hp (hp.trans_le hD) a c b
    linarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hr)]

theorem above {a c b D d : ℝ} (hp : 0 < D) (hd : D < d)
    (h : 1/D < b) (h0 : score a c b D = 0) : 0 < score a c b d := by
  have hs := support hp (hp.trans hd) a c b
  linarith [mul_pos (sub_pos.mpr hd) (sub_pos.mpr h)]

theorem approach {a c b d u : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hu : u < score a c b d) :
    ∃ p ∈ Ioo 0 b, u < score a c p d := by
  let r := min (b/2) ((score a c b d-u)/(2*d))
  have hp : 0 < r := lt_min (by positivity) (div_pos (sub_pos.mpr hu) (by positivity))
  have h1 : r ≤ b/2 := min_le_left _ _
  have h2 : r*(2*d) ≤ score a c b d-u := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨b-r, ⟨by linarith, by linarith⟩, ?_⟩
  unfold score at *
  linarith

theorem score_derivative {c : ℝ} {B F : ℝ → ℝ} (hc : 0 < c)
    (hB : HasDerivAt B (-(F c)/c) c) (a d : ℝ) :
    HasDerivAt (fun x => score a x (B x) d) ((1-d*F c)/c) c := by
  have h := (((hB.const_mul d).sub_const (Real.log d)).sub_const (Real.log a)).add
    (Real.hasDerivAt_log hc.ne')
  rw [show (1-d*F c)/c = d * (-(F c)/c) + c⁻¹ by field_simp; ring]
  exact h

theorem test_derivative {c y : ℝ} {B F : ℝ → ℝ} (hc : 0 < c)
    (hF : 0 < F c) (hB : HasDerivAt B (-(F c)/c) c) (hf : HasDerivAt F y c) (a : ℝ) :
    HasDerivAt (fun x => score a x (B x) ((F x)⁻¹))
      (-(B c - F c)*y/(F c)^2) c := by
  have hi := hf.inv hF.ne'
  have h := (((hi.mul hB).sub (hi.log (inv_pos.mpr hF).ne')).sub_const (Real.log a)).add
    (Real.hasDerivAt_log hc.ne')
  rw [show -(B c - F c)*y/(F c)^2 =
    -y/(F c)^2 * B c + (F c)⁻¹ * (-(F c)/c) - (-y/(F c)^2) / (F c)⁻¹ + c⁻¹ by
      field_simp
      ring]
  exact h

theorem root {a l r : ℝ} {B F : ℝ → ℝ} (hl : 0 < l) (hlr : l < r)
    (hB : ∀ c ∈ Icc l r, HasDerivAt B (-(F c)/c) c)
    (hf : ∀ c ∈ Icc l r, ∃ y > 0, HasDerivAt F y c)
    (hpos : ∀ c ∈ Icc l r, 0 < F c ∧ F c < B c)
    (hL : 0 < score a l (B l) ((F l)⁻¹))
    (hR : score a r (B r) ((F r)⁻¹) < 0) :
    ∃! c, c ∈ Ioo l r ∧ score a c (B c) ((F c)⁻¹) = 0 := by
  let f := fun x => score a x (B x) ((F x)⁻¹)
  have aux : ∀ c ∈ Icc l r, ∃ y < 0, HasDerivAt f y c := by
    intro c h
    obtain ⟨y,hy,hf'⟩ := hf c h
    obtain ⟨hp,hg⟩ := hpos c h
    refine ⟨_, ?_, test_derivative (hl.trans_le h.1) hp (hB c h) hf' a⟩
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hg)) hy) (pow_pos hp _)
  have hc : ContinuousOn f (Icc l r) := by
    intro c h
    obtain ⟨_,_,hd⟩ := aux c h
    exact hd.continuousAt.continuousWithinAt
  have hm : StrictAntiOn f (Icc l r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc l r) hc
    intro c h
    obtain ⟨y,hy,hd⟩ := aux c (interior_subset h)
    rw [hd.deriv]
    exact hy
  obtain ⟨c,hc',h⟩ := intermediate_value_Icc' hlr.le hc (show (0:ℝ) ∈ Icc (f r) (f l) from
    ⟨hR.le,hL.le⟩)
  refine ⟨c, ⟨⟨?_,?_⟩,h⟩, ?_⟩
  · refine hc'.1.lt_of_ne fun he => ?_
    subst c
    exact hL.ne' h
  · refine hc'.2.lt_of_ne fun he => ?_
    subst c
    exact hR.ne h
  · intro y hy
    exact hm.injOn (Ioo_subset_Icc_self hy.1) hc' (hy.2.trans h.symm)

theorem peak {a l r t D : ℝ} {B F : ℝ → ℝ} (hl : 0 < l) (ht : t ∈ Icc l r)
    (hB : ∀ c ∈ Icc l r, HasDerivAt B (-(F c)/c) c)
    (hm : MonotoneOn F (Icc l r))
    (hD : 0 < D) (he : D * F t = 1) (c : ℝ) (hc : c ∈ Icc l r) :
    score a c (B c) D ≤ score a t (B t) D := by
  let f := fun x => score a x (B x) D
  have aux : ∀ x ∈ Icc l r, HasDerivAt f ((1-D*F x)/x) x :=
    fun x h => score_derivative (hl.trans_le h.1) (hB x h) a D
  have hc' : ContinuousOn f (Icc l r) :=
    fun x h => (aux x h).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (Icc l r) :=
    fun x h => (aux x h).differentiableAt.differentiableWithinAt
  rcases le_total c t with h|h
  · have sub : Icc l t ⊆ Icc l r := Icc_subset_Icc le_rfl ht.2
    have up : MonotoneOn f (Icc l t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hc'.mono sub)
        (hd.mono (interior_subset.trans sub))
      intro x hx
      have hi : x ∈ Icc l t := interior_subset hx
      rw [(aux x (sub hi)).deriv]
      apply div_nonneg _ (hl.trans_le hi.1).le
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left
        (hm (sub hi) ht hi.2) hD.le).trans he.le)
    exact up ⟨hc.1,h⟩ ⟨ht.1,le_rfl⟩ h
  · have sub : Icc t r ⊆ Icc l r := Icc_subset_Icc ht.1 le_rfl
    have down : AntitoneOn f (Icc t r) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hc'.mono sub)
        (hd.mono (interior_subset.trans sub))
      intro x hx
      have hi : x ∈ Icc t r := interior_subset hx
      rw [(aux x (sub hi)).deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (hl.trans_le (sub hi).1).le
      exact sub_nonpos.mpr (he.ge.trans (mul_le_mul_of_nonneg_left
        (hm ht (sub hi) hi.1) hD.le))
    exact down ⟨le_rfl,ht.2⟩ ⟨h,hc.2⟩ h

/-- Exact threshold under a derivative identity, the endpoint and exterior
checks and a sharp upper envelope for the allowed spatial tests. -/
theorem threshold {a l r t L D d : ℝ} {B F : ℝ → ℝ} {valid : ℝ → ℝ → Prop}
    (hl : 0 < l) (ht : t ∈ Icc l r) (hr : r < L) (hD : 1 < D)
    (hB : ∀ c ∈ Icc l r, HasDerivAt B (-(F c)/c) c)
    (hm : MonotoneOn F (Icc l r))
    (he : D * F t = 1) (hg : F t < B t)
    (unit : ∀ c ∈ Ioo 0 L, score a c (B c) 1 ≤ 0)
    (exterior : ∀ c ∈ Ioo 0 L, c ∉ Icc l r → score a c (B c) D ≤ 0)
    (eq : score a t (B t) D = 0)
    (upper : ∀ c ∈ Ioo 0 L, ∀ b, valid c b → b ≤ B c)
    (tight : ∀ b ∈ Ioo 0 (B t), valid t b)
    (hd : 1 ≤ d) :
    (∃ c ∈ Ioo 0 L, ∃ b > 0, valid c b ∧ 0 < score a c b d) ↔ D < d := by
  have hp := zero_lt_one.trans hD
  have hd' := zero_lt_one.trans_le hd
  constructor
  · rintro ⟨c,hc,b,_,hv,hs⟩
    by_contra! h
    have hx : score a c (B c) D ≤ 0 := by
      by_cases inside : c ∈ Icc l r
      · exact (peak hl ht hB hm hp he c inside).trans eq.le
      · exact exterior c hc inside
    have hb := below hd h (unit c hc) hx
    have hu := mul_le_mul_of_nonneg_left (upper c hc b hv) hd'.le
    unfold score at hb hs
    linarith
  · intro h
    have hg' : 1/D < B t := by
      rw [show 1/D = F t by exact (div_eq_iff hp.ne').mpr ((mul_comm _ _).trans he).symm]
      exact hg
    have hbt := (div_pos zero_lt_one hp).trans hg'
    obtain ⟨b,hb,hpos⟩ := approach hbt hd' (above hp h hg' eq)
    exact ⟨t,⟨hl.trans_le ht.1,ht.2.trans_lt hr⟩,b,hb.1,tight b hb,hpos⟩

#print axioms formula
#print axioms support
#print axioms below
#print axioms above
#print axioms approach
#print axioms score_derivative
#print axioms test_derivative
#print axioms root
#print axioms peak
#print axioms threshold
end
end Filter134.Cutoff
