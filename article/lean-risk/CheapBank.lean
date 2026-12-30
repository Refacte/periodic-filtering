import Cheap
import Hat

namespace Periodic.CheapBank
open Periodic.Cheap Periodic.Hat Periodic.Taper
noncomputable section
set_option maxHeartbeats 900000

theorem tangent (x y : ℝ) : (y - x + 1) * Real.exp x ≤ Real.exp y := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_nonneg x)
  rwa [← Real.exp_add, sub_add_cancel] at h

theorem exponential (x y t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Real.exp ((1-t)*x+t*y) ≤ (1-t)*Real.exp x + t*Real.exp y := by
  let z := (1-t)*x+t*y
  have a := mul_le_mul_of_nonneg_left (tangent z x) (sub_nonneg.mpr ht.2)
  have b := mul_le_mul_of_nonneg_left (tangent z y) ht.1
  refine le_trans (le_of_eq ?_) (add_le_add a b)
  unfold z
  ring

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

theorem profile_upper (ha : ∀ i ∈ s, 0 ≤ a i) (l : ι → ℝ) (j : ℕ) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    profile s a l (j+t) ≤ (1-t)*profile s a l j + t*profile s a l (j+1) := by
  unfold profile
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro i hi
  have v := mul_le_mul_of_nonneg_left
    (exponential (-(l i*j)) (-(l i*(j+1))) t ht) (ha i hi)
  rw [show (1-t)*(-(l i*j))+t*(-(l i*(j+1))) = -(l i*(j+t)) by ring] at v
  exact v.trans_eq (by ring)

theorem shifts (s : Finset ι) (a l : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i) :
    HasSum (fun j : ℕ => profile s a l ((j:ℝ)+1)) (∑ i ∈ s, scale (a i) (l i)) := by
  exact hasSum_sum (fun i hi => gram_sum (a i) (hl i hi))

theorem cheap_profile (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) {R B : ℝ}
    (hw : (∑' i, Cheap.mass (profile s a l) (2*i)) -
          (∑' i, Cheap.mass (profile s a l) (2*i+1)) ≤ R)
    (hB : B ≤ ∑' i, Cheap.mass (profile s a l) i)
    (hs : (∑ i ∈ s, scale (a i) (l i)) ≤ 32*R) :
    B ≤ R + (∑ i ∈ s, scale (a i) (l i))/12 ∧ B ≤ 11*R/3 ∧ B ≤ 17*R := by
  have v := shifts s a l hl
  rw [← v.tsum_eq] at hs ⊢
  refine cheap (profile_cont s a l) ?_ v.summable (profile_upper ha l) hw hB hs
  exact fun x _ => Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (Real.exp_nonneg _)

#print axioms tangent
#print axioms exponential
#print axioms profile_upper
#print axioms shifts
#print axioms cheap_profile
end
end Periodic.CheapBank
