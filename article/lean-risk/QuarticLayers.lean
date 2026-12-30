import QuarticWeight
import QuarticChain
namespace Periodic.QuarticLayers
open QuarticMass QuarticRows QuarticChain Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {i j k : ℕ} {u x v c : ℝ}

def large (c : ℝ) (i j : ℕ) :=
  if 2 ≤ i then |c| * d^(i-2)*(1/10:ℝ)^(j-4) else 0
def small (c : ℝ) (i j : ℕ) :=
  if 2 ≤ i then 0 else |c| * d^i*(1/10:ℝ)^(j-5)

theorem low {a : ℕ → ℝ} {Y : ℝ} (hx : |x| ≤ u) (hu : u ≤ d)
    (hw : ∀ i, a i ≠ 0 → 22 ≤ i+2*j) (hk : j+k ≤ 4)
    (hy : Tendsto (fun n => ∑ i ∈ range n, a i*x^(i-k)) atTop (𝓝 Y))
    (hm : ∀ n, (∑ i ∈ range n, |a i| * d^(i+2*j-10)) ≤ D j k) :
    |Y| ≤ space u j k :=
  QuarticWeight.series hx hu d_pos hw hk hy hm

theorem mono (hx : |x| ≤ u) (hu : u ≤ d) (hv : 0 ≤ v) (hv' : v ≤ 1/10)
    (hj : 4 ≤ j) (hw : c ≠ 0 → 22 ≤ i+2*j) :
    |c*x^i*v^j| ≤ (large c i j*u^2+small c i j*v)*v^4 := by
  unfold large small
  by_cases h : 2 ≤ i
  · rw [if_pos h,if_pos h,zero_mul,add_zero]
    exact QuarticWeight.high hx hu hv hv' h hj
  · rw [if_neg h,if_neg h,zero_mul,zero_add]
    exact QuarticWeight.short hx hu hv hv' (lt_of_not_ge h) hw

theorem high {Y : ℝ} {e : ℕ × ℕ → ℝ} {s : ℕ → Finset (ℕ × ℕ)}
    (hx : |x| ≤ u) (hu : u ≤ d) (hv : 0 ≤ v) (hv' : v ≤ 1/10)
    (hj : ∀ n, ∀ p ∈ s n, 4 ≤ p.2) (hw : ∀ p, e p ≠ 0 → 22 ≤ p.1+2*p.2)
    (hy : Tendsto (fun n => ∑ p ∈ s n, e p*x^p.1*v^p.2) atTop (𝓝 Y))
    (ha : ∀ n, ∑ p ∈ s n, large (e p) p.1 p.2 ≤ A)
    (hb : ∀ n, ∑ p ∈ s n, small (e p) p.1 p.2 ≤ B) :
    |Y| ≤ (A*u^2+B*v)*v^4 := by
  apply le_of_tendsto hy.abs
  apply Eventually.of_forall
  intro n
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum fun p hp => mono hx hu hv hv' (hj n p hp) (hw p))
  rw [← sum_mul,sum_add_distrib,← sum_mul,← sum_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_right (ha n) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (hb n) hv)) (by positivity)

#print axioms low
#print axioms mono
#print axioms high
end
end Periodic.QuarticLayers

