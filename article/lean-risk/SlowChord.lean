import ArcCubic
import Mathlib.Analysis.Convex.Function
namespace Periodic.SlowChord
noncomputable section
open Set
set_option maxHeartbeats 2200000

/-- Convex chord to the left and consecutive secants to the right.
    The unit density ratio applies to the preceding cell. -/
theorem secants {p : ℝ → ℝ} {x t : ℝ} (c : ConvexOn ℝ (Ici 0) p)
    (m : AntitoneOn p (Ici 0)) (hx : 1 ≤ x) (ht : t ∈ Icc (0:ℝ) 1)
    (ratio : 0.998*p (x-1) ≤ p x) :
    (0 ≤ p (x-t)-p x ∧ p (x-t)-p x ≤ p x/499*t) ∧
    (0 ≤ p x-p (x+t) ∧ p x-p (x+t) ≤ p x/499*t) := by
  have ht0 := ht.1
  have ht1 := ht.2
  have l : x-1 ∈ Ici (0:ℝ) := sub_nonneg.mpr hx
  have j : x ∈ Ici (0:ℝ) := by rw [mem_Ici]; linarith
  have r : x+t ∈ Ici (0:ℝ) := add_nonneg (show 0 ≤ x from j) ht0
  have d := mul_le_mul_of_nonneg_right ratio ht0
  constructor
  · have g := c.2 l j ht0 (sub_nonneg.mpr ht1) (by ring)
    simp only [smul_eq_mul] at g
    rw [show t*(x-1)+(1-t)*x=x-t by ring] at g
    exact ⟨sub_nonneg.mpr (m (mem_Ici.mpr (by linarith)) j (by linarith)),by linarith only [g,d]⟩
  · have hp : 0 < 1+t := by linarith
    have g := c.2 l r (div_nonneg ht0 hp.le) (div_nonneg zero_le_one hp.le)
      (show t/(1+t)+1/(1+t)=1 by field_simp;ring)
    simp only [smul_eq_mul] at g
    rw [show t/(1+t)*(x-1)+1/(1+t)*(x+t)=x by field_simp;ring] at g
    field_simp at g
    exact ⟨sub_nonneg.mpr (m j r (by linarith)),by linarith only [g,d]⟩

/-- K is the curvature correction after removing the chord and the
    constant-curvature quadratic, with orientation chosen so W is
    nonnegative. This uses cubic interpolation, avoiding quadrature. -/
theorem cubic {K D W : ℝ → ℝ} {p t : ℝ} (hp : 0 < p)
    (cell : Local.Cell K D W) (k0 : K 0 = 0) (k1 : K 1 = 0)
    (s : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ W u ∧ W u ≤ p/499*u)
    (ht : t ∈ Icc (0:ℝ) 1) :
    -(p*t/2994) ≤ K t ∧ K t ≤ 0 := by
  obtain ⟨u,hu,e⟩ := ArcCubic.interpolation cell (p/499) le_rfl le_rfl zero_lt_one k0 k1 t ht
  obtain ⟨v,hv,f⟩ := ArcCubic.interpolation cell 0 le_rfl le_rfl zero_lt_one k0 k1 t ht
  have z := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have pt := mul_nonneg hp.le (pow_nonneg ht.1 3)
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (s u hu).2 z,e,pt]
  · linarith only [mul_nonneg (s v hv).1 z,f]

/-- Oriented endpoint and curvature errors have opposite signs. -/
theorem nominal {p t e K : ℝ} (hp : 0 < p) (ht : 0 ≤ t)
    (ee : 0 ≤ e) (es : e ≤ p/499) (kl : -(p*t/2994) ≤ K) (ku : K ≤ 0) :
    |3/32*e*t+K| ≤ p*t/2994 := by
  apply abs_le.mpr
  constructor
  · linarith only [kl,mul_nonneg ee ht]
  · linarith only [ku,mul_le_mul_of_nonneg_right es ht,mul_nonneg hp.le ht]

/-- In either orientation a pair of small neighboring discrepancies
    gives the tested affine barrier. -/
theorem dominate {p t z w e : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hp : 0 < p)
    (z0 : 0.0015*p ≤ z) (w0 : -(1.025*z) ≤ w) (err : -(p*t/2994) ≤ e) :
    z*(1-9/4*t) ≤ (1-t)*z+t*w+e := by
  linarith only [mul_le_mul_of_nonneg_right z0 ht.1,mul_le_mul_of_nonneg_right w0 ht.1,
    err,mul_nonneg hp.le ht.1]

theorem close {p t z w e : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hp : 0 < p)
    (hz : |z| ≤ 0.0015*p) (hw : |w| ≤ 0.0015*p) (he : |e| ≤ p*t/2994) :
    |(1-t)*z+t*w+e| < 0.002*p := by
  have h := sub_nonneg.mpr ht.2
  have e := (mul_le_mul_of_nonneg_left ht.2 hp.le)
  refine (abs_add_le _ _).trans_lt ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h,abs_of_nonneg ht.1]
  linarith only [mul_le_mul_of_nonneg_left hz h,mul_le_mul_of_nonneg_left hw ht.1,he,e,hp]

#print axioms secants
#print axioms cubic
#print axioms nominal
#print axioms dominate
#print axioms close
end
end Periodic.SlowChord
