import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PoleWeighted
namespace Periodic.PoleDensity
noncomputable section
open PoleSchedule PoleDecay PoleSeries PoleWeighted Finset Real
set_option maxHeartbeats 2800000
variable {n i j d : ℕ} {Y B v : ℝ} {z : ℕ → ℝ}

/-- The reciprocal moment factor is bounded by 4L² on a fast spike. -/
def edge (j d : ℕ) (v : ℝ) :=
  4*(rate j:ℝ)^2 * (2:ℝ)^((power j d:ℝ) + (rate j:ℝ)*v)

theorem near (h : j ≤ i) (hv : 0 ≤ v) (hl : (rate i:ℝ)*v ≤ 1) :
    edge j d v ≤ 8*(rate i:ℝ)^2*2^power j d := by
  have hm : (rate j:ℝ) ≤ rate i := by exact_mod_cast rising.monotone h
  have ha : (power j d:ℝ) + (rate j:ℝ)*v ≤ (power j d:ℝ) + 1 :=
    add_le_add_right ((mul_le_mul_of_nonneg_right hm hv).trans hl) _
  have hw := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2) (power j d:ℝ) 1,
      Real.rpow_one,Real.rpow_intCast] at hw
  unfold edge
  have hz : (0:ℝ) ≤ 2^power j d := (zpow_pos (by norm_num) _).le
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
  linarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (rate j:ℝ)),
                 mul_le_mul_of_nonneg_right h₂ hz]

theorem far (h : 2*power j d ≤ -3*(rate j:ℤ)) (hv : v ≤ 1/2) :
    edge j d v ≤ rem (rate j) := by
  have hm : 2*(power j d:ℝ) ≤ -3*(rate j:ℝ) := by exact_mod_cast h
  have ha : (power j d:ℝ)+(rate j:ℝ)*v ≤ -(rate j:ℝ) := by
    linarith only [hm,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) (rate j))]
  have hw := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] at hw
  unfold edge rem
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

theorem density (hd : d ≤ 4*i+4) (hb : 0.99 ≤ B) (hy : Y ≤ 8*B)
    (hv : 0 ≤ v) (hl : (rate i:ℝ)*v ≤ 1)
    (h : ∀ j < n, z j ≤ edge j d v) :
    Y+∑ j ∈ range n, z j ≤ 9*(rate i:ℝ)^2*(B+spikes n d) := by
  have hi : (1:ℝ) ≤ rate i := by exact_mod_cast (show 1 ≤ rate i by have := bounds i; omega)
  have hi' : (1:ℝ) ≤ (rate i:ℝ)^2 := one_le_pow₀ hi
  apply PoleWeighted.uniform hi' hb
  · linarith only [hy,mul_le_mul_of_nonneg_right hi' (show 0 ≤ B by linarith only [hb])]
  intro j hj
  rcases le_or_gt j i with w|w
  · exact Or.inl ((h j hj).trans (near w hv hl))
  have ht : (2:ℝ) ≤ rate i := by exact_mod_cast (show 2 ≤ rate i by have := bounds i; omega)
  have hh : v ≤ 1/2 := by linarith only [mul_le_mul_of_nonneg_right ht hv,hl]
  exact Or.inr ((h j hj).trans (far (PoleWeighted.far w hd) hh))

theorem finalCell (hy : Y ≤ 1/0.49) (hv : v ≤ 1/2) (h : ∀ j < n, z j ≤ edge j 0 v) :
    Y+∑ j ∈ range n, z j ≤ 2.1 := by
  have hh (j : ℕ) (hj : j ∈ range n) : z j ≤ rem (rate j) := by
    apply (h j (mem_range.mp hj)).trans
    apply far _ hv
    have he : (0:ℤ)-2-4*j ≤ -2 := by omega
    have hl := mul_le_mul_of_nonneg_left he (show (0:ℤ) ≤ rate j by omega)
    have hb := bounds j
    unfold power
    rw [Nat.cast_zero]
    omega
  linarith only [hy,sum_le_sum hh,PoleDecay.uniform n]

#print axioms near
#print axioms far
#print axioms density
#print axioms finalCell
end
end Periodic.PoleDensity
