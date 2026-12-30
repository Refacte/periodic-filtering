import MatchedThirtyThree
namespace Periodic.DividedPhysical
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Real
variable {m J : ℕ} {v t : ℝ}

theorem parameter (hm : 7 ≤ m) (hj : 32*(10*m) ≤ J)
    (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (he : EscapeLimit.G v = t/2^J) :
    |v| ≤ (1/4*(1/(m:ℝ)))^2 := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJ : 32*(m:ℝ) ≤ J := by exact_mod_cast (show 32*m ≤ J by omega)
  rw [abs_of_nonneg hv]
  apply (MatchedThirtyThree.inverse hv ht ht' (by omega) he).2.le.trans
  have a := pow_le_pow_left₀ (show (0:ℝ) ≤ 32*m by positivity) hJ 2
  have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2)
    (sq_nonneg (m:ℝ))
  field_simp
  nlinarith only [a,b]

theorem middle {x : ℕ → ℝ} {n : ℕ} (hm : 7 ≤ m)
    (hv : 0 ≤ v) (hF : ∀ i < n, x (i+1) = x i + (x i^2+v)/2)
    (ha : -(5/2)/(10*(m:ℝ)) ≤ x 0) (hc : x n ≤ (5/2)/(10*(m:ℝ))) :
    x n - x 0 ≤ 5/(10*(m:ℝ)) ∧ (∀ i < n, |x i| ≤ 1/4*(1/(m:ℝ))) := by
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have h1 : (5/2)/(10*(m:ℝ)) = 1/4*(1/(m:ℝ)) := by field_simp; ring
  have h2 : 5/(10*(m:ℝ)) = 2*(1/4*(1/(m:ℝ))) := by field_simp; ring
  rw [neg_div,h1] at ha
  rw [h1] at hc
  have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => rw [hF j hj]; exact (ih (by omega)).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨by linarith, fun i hi => abs_le.mpr ⟨ha.trans (mono 0 i (by omega) hi.le),
    (mono i n hi.le le_rfl).trans hc⟩⟩

#print axioms parameter
#print axioms middle
end
end Periodic.DividedPhysical
