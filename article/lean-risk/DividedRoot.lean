import DividedPhysical
import DividedConsistency
namespace Periodic.DividedRoot
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedPrimitive
open Periodic.DividedSize Periodic.DividedSolve Periodic.DividedBudget Filter Topology
open Periodic.InverseIteration Real
variable {m p J : ℕ} {v t : ℝ} {E : Index → ℝ}

/-- Consistency at the physical parameter, given the two end bounds, the
    analytic source data, and the phase identity before discarding the middle. -/
theorem consistency (hp : 1 ≤ p) (hm : m = (p+13)/2)
    (hj : 32*(10*m) ≤ J) (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2)
    (hG : EscapeLimit.G v = t/2^J) (he : ∀ u, size (box u) (rad (3/4)) E ≤ 12)
    (n : ℕ) (x e : ℕ → ℝ)
    (ha : -(5/2)/(10*(m:ℝ)) ≤ x 0) (hc : x n ≤ (5/2)/(10*(m:ℝ)))
    (hF : ∀ i < n, x (i+1) = x i + (x i^2+v)/2)
    (hE : ∀ i < n, Tendsto (fun u => value u E (x i) v) atTop (𝓝 (e i)))
    (h0 : ∀ i < n, Tendsto (fun u => value u E (x i) (-(x i)^2)) atTop (𝓝 0))
    {R c : ℝ} (hu : |c| ≤ 2)
    (hid : 2*π/√v = R + c * ∑ i ∈ range n, e i) :
    |2*π/√v - (R + c * (P m (Q m (quotient E)) (x n) v -
      P m (Q m (quotient E)) (x 0) v))| < unit p /128 := by
  have h := (DividedScale.degree hp hm).1
  have h1 := DividedPhysical.parameter h hj hv ht ht' hG
  have h2 := DividedPhysical.middle h hv hF ha hc
  exact DividedConsistency.phase hp hm he h1 hv n x e h2.1 h2.2 hF hE h0 hu hid

#print axioms consistency
end
end Periodic.DividedRoot
