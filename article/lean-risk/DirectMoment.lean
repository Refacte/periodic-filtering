import Physical

namespace Periodic.DirectMoment
noncomputable section
open Set Physical intervalIntegral
set_option maxHeartbeats 2000000

variable {p : ℝ → ℝ} {t : ℝ}

def part (p : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, u*p u

theorem identity (hp : Continuous p) (t : ℝ) :
    part p t = t*primitive p t - primitive (primitive p) t := by
  have h (x : ℝ) (_ : x ∈ uIcc (0:ℝ) t) :
      HasDerivAt (fun v => v*primitive p v - primitive (primitive p) v) (x*p x) x := by
    refine (((hasDerivAt_id' x).mul (primitive_deriv hp x)).sub
      (primitive_deriv (primitive_cont hp) x)).congr_deriv ?_
    ring
  have c : Continuous (fun u : ℝ => u*p u) := by fun_prop
  unfold part
  rw [integral_eq_sub_of_hasDerivAt h (c.intervalIntegrable _ _)]
  simp [primitive]

theorem scaled (hp : Continuous p) (hm : AntitoneOn p (Icc 0 1)) (ht : t ∈ Ioo (0:ℝ) 1) :
    t^2*R p ≤ part p t := by
  have c : Continuous (fun u : ℝ => u*p u) := by fun_prop
  have g := integral_comp_mul_left (a := (0:ℝ)) (b:=1) (fun u => u*p u) ht.1.ne'
  simp only [mul_zero,mul_one,smul_eq_mul] at g
  have m : (∫ u in (0:ℝ)..1, t*(u*p u)) ≤ ∫ u in (0:ℝ)..1, t*u*p (t*u) := by
    apply integral_mono_on zero_le_one
      ((continuous_const.mul c).intervalIntegrable _ _)
      ((show Continuous (fun u : ℝ => t*u*p (t*u)) by fun_prop).intervalIntegrable _ _)
    intro u hu
    change t * (u * p u) ≤ _
    rw [← mul_assoc]
    have tu := mul_le_of_le_one_left hu.1 ht.2.le
    have hz := mul_nonneg ht.1.le hu.1
    exact mul_le_mul_of_nonneg_left (hm ⟨hz,tu.trans hu.2⟩ hu tu) hz
  rw [integral_const_mul,g] at m
  have a := mul_le_mul_of_nonneg_left m ht.1.le
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel₀ ht.1.ne',one_mul] at a
  simpa only [part,R,pow_two] using a

theorem split (hp : Continuous p) (t : ℝ) :
    R p - part p t = ∫ u in t..1, u*p u := by
  have c : Continuous (fun u : ℝ => u*p u) := by fun_prop
  exact sub_eq_iff_eq_add'.mpr (integral_add_adjacent_intervals
    (c.intervalIntegrable 0 t) (c.intervalIntegrable t 1)).symm

theorem miss (hp : Continuous p) (ht : t ∈ Icc (0:ℝ) 1) {Q : ℝ} (hq : 0 ≤ Q)
    (h : ∀ u ∈ Icc t 1, p u ≤ Q) :
    R p - (1-t)*Q ≤ part p t := by
  have c : Continuous (fun u : ℝ => u*p u) := by fun_prop
  have m : (∫ u in t..1, u*p u) ≤ ∫ _ in t..1, Q := by
    apply integral_mono_on ht.2 (c.intervalIntegrable _ _) intervalIntegrable_const
    intro u hu
    exact (mul_le_mul_of_nonneg_left (h u hu) (ht.1.trans hu.1)).trans
      (mul_le_of_le_one_left hq hu.2)
  rw [← split hp,integral_const,smul_eq_mul] at m
  linarith

#print axioms identity
#print axioms scaled
#print axioms split
#print axioms miss
end
end Periodic.DirectMoment
