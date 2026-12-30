import CapOne
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Periodic.CapTable
open Taper CapTwo CapRate CapRange
noncomputable section
set_option maxHeartbeats 1800000

def tangent (l x : ℝ) := (l*(2-x)+1)*(x/2)^4

theorem tangent_mass (l : ℝ) : mass (tangent l) 1 = (31+17*l)/240 := by
  let F := fun t : ℝ => ((1+l)*t + ((3+2*l)/2)*t^2 + ((2-l)/3)*t^3 +
    ((-2-4*l)/4)*t^4 + ((-3-l)/5)*t^5 + (4*l/6)*t^6)/16
  let p := fun t : ℝ => t*tangent l (1-1+t)+(1-t)*tangent l (1+t)
  have hd (t : ℝ) : HasDerivAt F (p t) t := by
    have d := hasDerivAt_id' t
    have d1 := d.const_mul (1+l)
    have d2 := (d.pow 2).const_mul ((3+2*l)/2)
    have d3 := (d.pow 3).const_mul ((2-l)/3)
    have d4 := (d.pow 4).const_mul ((-2-4*l)/4)
    have d5 := (d.pow 5).const_mul ((-3-l)/5)
    have d6 := (d.pow 6).const_mul (4*l/6)
    apply ((((((d1.add d2).add d3).add d4).add d5).add d6).div_const 16).congr_deriv
    dsimp only [p,tangent]
    ring
  have hc : Continuous p := by unfold p tangent;fun_prop
  change (∫ t in (0:ℝ)..1,p t) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  unfold F
  ring

theorem bracket : left 0 < 3/16 ∧ 3/16 < left 1 := by
  constructor
  · have e : profile 0 = tangent 0 := by funext x;simp [profile,tangent]
    rw [left,e,tangent_mass]
    norm_num
  · have u : mass (tangent 1) 1 ≤ left 1 := by
      apply CapTwo.compare (by unfold tangent;fun_prop) (by unfold profile;fun_prop)
      intro t _ _
      exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)
    rw [tangent_mass] at u
    linarith

theorem increasing : StrictMono left := by
  intro x y h
  have cmp {t : ℝ} (ht : t ≤ 2) : profile x t ≤ profile y t :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr ht))) (by positivity)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (by unfold profile;fun_prop) (by unfold profile;fun_prop)
  · intro t ht
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (cmp (by linarith [ht.2])) ht.1.le
    · exact mul_le_mul_of_nonneg_left (cmp (by linarith [ht.2])) (sub_nonneg.mpr ht.2)
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    norm_num [profile]
    linarith [Real.exp_lt_exp.mpr h]

theorem continuous_left : Continuous left := by
  unfold left mass profile
  fun_prop

theorem lower_critical : ∃ w : ℝ, 0 < w ∧ w < 1 ∧ left w = 3/16 ∧
    ∀ l : ℝ, (3/16 ≤ left l ↔ w ≤ l) := by
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) continuous_left.continuousOn
    (show (3:ℝ)/16 ∈ Set.Icc _ _ from ⟨bracket.1.le,bracket.2.le⟩)
  have hl : 0 < z := hz.1.lt_of_ne (fun g => by rw [← g] at e; linarith [bracket.1])
  have hu : z < 1 := hz.2.lt_of_ne (fun g => by rw [g] at e; linarith [bracket.2])
  exact ⟨z,hl,hu,e,fun l => by rw [← e]; exact increasing.le_iff_le⟩

def guarantee (a l : ℝ) (N n : ℕ) : Prop :=
  ∀ k ≥ N, ∀ j ≥ 4*k+n, heights a l k j = 3/32 * samples a l k j

theorem table :
    ∃ w z : ℝ, 0 < w ∧ w < 1 ∧ left w = 3/16 ∧
      1.99541 < z ∧ z < 1.99543 ∧ threshold z = 3/16 ∧
      ∀ (a l : ℝ), 0 < a → 0 < l → ∀ N n : ℕ, 1 ≤ N →
       (guarantee a l N n ↔ l ≤ z ∧ (3 ≤ n ∨ (n = 2 ∧ w ≤ l))) := by
  obtain ⟨w,wp,wu,we,hw⟩ := lower_critical
  obtain ⟨z,zp,zu,ze,hz⟩ := critical
  refine ⟨w,z,wp,wu,we,zp,zu,ze,?_⟩
  intro a l ha hl N n hn
  have hk : 0 < (N:ℝ) := by exact_mod_cast hn
  by_cases h3 : 3 ≤ n
  · constructor
    · intro g
      refine ⟨(hz l hl).mp ?_,Or.inl h3⟩
      by_contra! h
      exact (clipped ha hl h hk (show 5*(N:ℝ) ≤ ((5*N+n:ℕ):ℝ) by push_cast;linarith)).ne
        (g N le_rfl _ (by omega))
    · intro h k hk' j hj
      have hp : 0 < (k:ℝ) := by exact_mod_cast hn.trans hk'
      exact offset_three ha.le hl ((hz l hl).mpr h.1) hp
        (by exact_mod_cast (show 4*k+3 ≤ j by omega))
  by_cases h2 : n = 2
  · subst n
    unfold guarantee
    rw [exact_two ha hl N hn,hz l hl,hw]
    simp
  · have u : ¬ guarantee a l N n := fun g =>
      CapOne.impossible ha hl N (fun k h k' h' => g k h k' (by omega))
    simp [u,h3,h2]

#print axioms tangent_mass
#print axioms bracket
#print axioms increasing
#print axioms continuous_left
#print axioms lower_critical
#print axioms table
end
end Periodic.CapTable
