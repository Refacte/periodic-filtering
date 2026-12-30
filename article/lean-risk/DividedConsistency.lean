import DividedFiftyTwo
import DividedScale
namespace Periodic.DividedConsistency
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedPrimitive
open Periodic.DividedSize Periodic.DividedSolve Periodic.DividedBudget Filter Topology
open Periodic.InverseIteration

variable {m p : ℕ} {v : ℝ} {E : Index → ℝ}

theorem telescope (n : ℕ) (f e : ℕ → ℝ) :
    (∑ i ∈ range n, (e i - f (i+1) + f i)) = (∑ i ∈ range n, e i) - f n + f 0 := by
  simp only [sum_add_distrib,sum_sub_distrib]
  have h := sum_range_sub f n
  rw [sum_sub_distrib] at h
  linarith only [h]

theorem phase (hp : 1 ≤ p) (hm : m = (p+13)/2)
    (he : ∀ t, size (box t) (rad (3/4)) E ≤ 12)
    (hv : |v| ≤ (1/4*(1/(m:ℝ)))^2) (hv0 : 0 ≤ v)
    (n : ℕ) (x e : ℕ → ℝ) (hl : x n - x 0 ≤ 5/(10*(m:ℝ)))
    (hx : ∀ i < n, |x i| ≤ 1/4*(1/m))
    (hF : ∀ i < n, x (i+1) = x i + (x i^2+v)/2)
    (hE : ∀ i < n, Tendsto (fun t => value t E (x i) v) atTop (𝓝 (e i)))
    (h0 : ∀ i < n, Tendsto (fun t => value t E (x i) (-(x i)^2)) atTop (𝓝 0))
    {L R c : ℝ} (hc : |c| ≤ 2)
    (hid : L = R + c * ∑ i ∈ range n, e i) :
    |L - (R + c * (P m (Q m (quotient E)) (x n) v -
      P m (Q m (quotient E)) (x 0) v))| < unit p /128 := by
  have h1 := DividedFiftyTwo.travel (DividedScale.degree hp hm).1 he
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) hv hv0 n x e hx hF hE h0
  have h2 := (abs_sum_le_sum_abs _ _).trans h1
  rw [telescope n (fun i => P m (Q m (quotient E)) (x i) v) e] at h2
  have h3 := mul_le_mul hc h2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
  apply lt_of_le_of_lt _ (DividedScale.residual hp hm hl)
  rw [← abs_mul] at h3
  apply (le_of_eq ?_).trans h3
  congr 1
  rw [hid]
  ring

#print axioms telescope
#print axioms phase
end
end Periodic.DividedConsistency
