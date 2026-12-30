import DividedQuotient
import DividedSlope
namespace Periodic.DividedFiftyTwo
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights Periodic.DividedPrimitive
open Periodic.DividedSize Periodic.DividedSolve Periodic.DividedBudget Filter Topology

variable {m : ℕ} {r θ : ℝ} {E : Index → ℝ}

theorem radius (hm : 7 ≤ m) :
    (0:ℝ) ≤ 1/(m:ℝ) ∧ 1/(m:ℝ) ≤ 1/7 ∧ (m:ℝ)*(1/m) ≤ 1 := by
  have h : (7:ℝ) ≤ m := by exact_mod_cast hm
  have h' : (0:ℝ) < m := by linarith
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h,by simp [h'.ne']⟩

theorem norms (hm : 7 ≤ m) (he : ∀ t, size (box t) (rad (3/4)) E ≤ 12) :
    let A := quotient E
    let q := Q m A
    size (box m) (rad (1/m)) q ≤ 172 ∧
    (∑ a ∈ box m, |q a / (a.1+1:ℝ)| * (1/(m:ℝ))^(wt a+1)) ≤ 172 * (1/(m:ℝ)) ∧
    ∀ t, size (box t) (rad (1/m)) (D m A) ≤ 172 := by
  obtain ⟨h,u,r⟩ := radius hm
  exact DividedLimit.unit (budget h u E he) h r

theorem bound (hm : 7 ≤ m) (he : ∀ t, size (box t) (rad (3/4)) E ≤ 12)
    (hθ : 0 ≤ θ) (hu : θ ≤ 1) {x v e : ℝ}
    (hx : |x| ≤ θ*(1/m)) (hv : |v| ≤ (θ*(1/m))^2) (hv0 : 0 ≤ v)
    (hE : Tendsto (fun t => value t E x v) atTop (𝓝 e))
    (h0 : Tendsto (fun t => value t E x (-x^2)) atTop (𝓝 0)) :
    |e - P m (Q m (quotient E)) (x+(x^2+v)/2) v + P m (Q m (quotient E)) x v| ≤
    (θ^m * 172) * ((x^2+v)/2) := by
  obtain ⟨h,u,r⟩ := radius hm
  exact DividedLimit.one (budget h u E he) h r hθ hu hx hv hv0 (DividedQuotient.limit hE h0)

theorem travel (hm : 7 ≤ m) (he : ∀ t, size (box t) (rad (3/4)) E ≤ 12)
    (hθ : 0 ≤ θ) (hu : θ ≤ 1) {v : ℝ} (hv : |v| ≤ (θ*(1/m))^2) (hv0 : 0 ≤ v)
    (n : ℕ) (x e : ℕ → ℝ)
    (hx : ∀ i < n, |x i| ≤ θ*(1/m))
    (hF : ∀ i < n, x (i+1) = x i + (x i^2+v)/2)
    (hE : ∀ i < n, Tendsto (fun t => value t E (x i) v) atTop (𝓝 (e i)))
    (h0 : ∀ i < n, Tendsto (fun t => value t E (x i) (-(x i)^2)) atTop (𝓝 0)) :
    ∑ i ∈ range n, |e i - P m (Q m (quotient E)) (x (i+1)) v +
        P m (Q m (quotient E)) (x i) v| ≤
    (θ^m * 172) * (x n - x 0) := by
  rw [← sum_range_sub x n, mul_sum]
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  rw [hF i h,add_sub_cancel_left]
  exact bound hm he hθ hu (hx i h) hv hv0 (hE i h) (h0 i h)

#print axioms radius
#print axioms norms
#print axioms bound
#print axioms travel
end
end Periodic.DividedFiftyTwo
