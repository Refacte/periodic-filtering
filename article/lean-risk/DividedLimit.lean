import DividedEvaluation
import DividedCancellation
namespace Periodic.DividedLimit
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedSolve
open Periodic.DividedPrimitive Periodic.DividedSize Filter Topology

variable {m : ℕ} {r θ : ℝ} {A : Index → ℝ}

def source (r : ℝ) (A : Index → ℝ) := ∀ t, size (box t) (rad r) A ≤ 43

theorem unit (ha : source r A) (hr : 0 ≤ r) (hm : m*r ≤ (1:ℝ)) :
    size (box m) (rad r) (Q m A) ≤ 172 ∧
    (∑ a ∈ box m, |Q m A a / (a.1+1:ℝ)| * r^(wt a+1)) ≤ 172 * r ∧
    ∀ t, size (box t) (rad r) (D m A) ≤ 172 := by
  refine ⟨(solve hr hm le_rfl A (ha _)).1,
    DividedCancellation.integrated hr hm le_rfl A (ha _),fun t => ?_⟩
  apply le_trans _ (solve hr hm (show 2*m ≤ t+2*m by omega) A (ha _)).2
  exact monotone _ _ _ (fun a => pow_nonneg hr _)
    (fun a h => inside.mpr (lt_of_lt_of_le (inside.mp h) (by omega))) _ _ (fun _ _ => le_rfl)

theorem one (ha : source r A) (hr : 0 ≤ r) (hm : m*r ≤ (1:ℝ)) (hθ : 0 ≤ θ) (hu : θ ≤ 1)
    {x v E : ℝ} (hx : |x| ≤ θ*r) (hv : |v| ≤ (θ*r)^2) (hv0 : 0 ≤ v)
    (he : Tendsto (fun t => (x^2+v)/2 * value t A x v) atTop (𝓝 E)) :
    |E - P m (Q m A) (x+(x^2+v)/2) v + P m (Q m A) x v| ≤
    (θ^m * 172) * ((x^2+v)/2) := by
  apply le_of_tendsto ((he.sub_const (P m (Q m A) (x+(x^2+v)/2) v)).add_const
    (P m (Q m A) x v)).abs
  filter_upwards [eventually_ge_atTop (2*m)] with t ht
  rw [DividedCancellation.identity ht, abs_mul, abs_of_nonneg
    (show 0 ≤ (x^2+v)/2 by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (DividedEvaluation.uniform hr hm ht A (ha t) hθ hu hx hv)
    (by positivity)

#print axioms unit
#print axioms one
end
end Periodic.DividedLimit
