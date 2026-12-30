import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open MeasureTheory
namespace Periodic.Cheap
noncomputable section

/-- Zero-height recovery cost on a unit cell by Green integration. -/
def mass (p : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ t in (0:ℝ)..1, p ((j:ℝ)+t) * (t*(1-t)/2)

/-- The first moment of the symmetric parabolic weight under a linear chord. -/
theorem weighted (u v : ℝ) :
    (∫ t in (0:ℝ)..1, ((1-t)*u+t*v) * (t*(1-t)/2)) = (u+v)/24 := by
  let F := fun t : ℝ => u/4*t^2 + ((v-2*u)/6)*t^3 + ((u-v)/8)*t^4
  have hd (x : ℝ) : HasDerivAt F (((1-x)*u+x*v)*(x*(1-x)/2)) x := by
    have h := hasDerivAt_id' x
    have e := (((h.pow 2).const_mul (u/4)).add
      ((h.pow 3).const_mul ((v-2*u)/6))).add ((h.pow 4).const_mul ((u-v)/8))
    apply e.congr_deriv
    norm_num
    ring
  have hc : Continuous (fun t : ℝ => ((1-t)*u+t*v) * (t*(1-t)/2)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  unfold F
  ring

theorem chord {p : ℝ → ℝ} (hp : Continuous p) (j : ℕ)
    (hu : ∀ t ∈ Set.Icc (0:ℝ) 1, p ((j:ℝ)+t) ≤ (1-t)*p j + t*p (j+1)) :
    mass p j ≤ (p j+p (j+1))/24 := by
  have hc : Continuous (fun t : ℝ => p ((j:ℝ)+t) * (t*(1-t)/2)) := by fun_prop
  have hh : Continuous (fun t : ℝ => ((1-t)*p j+t*p (j+1)) * (t*(1-t)/2)) := by fun_prop
  unfold mass
  rw [← weighted]
  refine intervalIntegral.integral_mono_on (by norm_num)
    (hc.intervalIntegrable _ _) (hh.intervalIntegrable _ _) ?_
  intro t ht
  exact mul_le_mul_of_nonneg_right (hu t ht)
    (div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (by norm_num))

theorem parts {x : ℕ → ℝ} (h : Summable x) :
    Summable (fun i => x (2*i)) ∧ Summable (fun i => x (2*i+1)) ∧
    (∑' i, x (2*i)) + (∑' i, x (2*i+1)) = ∑' i, x i := by
  have a : Summable (fun i => x (2*i)) :=
    h.comp_injective (i:=fun i => 2*i) (by intro i j h; dsimp at h; omega)
  have b : Summable (fun i => x (2*i+1)) :=
    h.comp_injective (i:=fun i => 2*i+1) (by intro i j h; dsimp at h; omega)
  exact ⟨a,b,tsum_even_add_odd (f:=x) a b⟩

theorem odd_cost {x y : ℕ → ℝ} (hx : Summable x) (hy : Summable y)
    (h : ∀ i, x (2*i+1) ≤ (y (2*i)+y (2*i+1))/24) :
    2*(∑' i, x (2*i+1)) ≤ (∑' i, y i)/12 := by
  obtain ⟨a,b,e⟩ := parts hy
  have v := (parts hx).2.1.tsum_le_tsum h ((a.add b).div_const 24)
  rw [tsum_div_const,a.tsum_add b,e] at v
  linarith

theorem alternating {x y : ℕ → ℝ} {R : ℝ} (hx : Summable x) (hy : Summable y)
    (h : ∀ i, x (2*i+1) ≤ (y (2*i)+y (2*i+1))/24)
    (hw : (∑' i, x (2*i)) - (∑' i, x (2*i+1)) ≤ R) :
    (∑' i, x i) ≤ R + (∑' i, y i)/12 := by
  linarith only [odd_cost hx hy h, (parts hx).2.2, hw]

/-- Summability of h_j follows from summability of the density samples. -/
theorem masses {p : ℝ → ℝ} (hp : Continuous p)
    (hn : ∀ t ≥ 0, 0 ≤ p t) (hy : Summable (fun j : ℕ => p ((j:ℝ)+1)))
    (hu : ∀ (j : ℕ) t, t ∈ Set.Icc (0:ℝ) 1 →
      p ((j:ℝ)+t) ≤ (1-t)*p j + t*p (j+1)) : Summable (mass p) := by
  have hf : Summable (fun j : ℕ => p j) := by
    apply (summable_nat_add_iff 1).1
    simpa only [Nat.cast_add,Nat.cast_one] using hy
  refine Summable.of_nonneg_of_le ?_ (fun j => chord hp j (hu j)) ((hf.add hy).div_const 24)
  intro j
  unfold mass
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro t ht
  exact mul_nonneg (hn _ (add_nonneg (by positivity) ht.1))
    (div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (by norm_num))

/-- The caller supplies the risk bound from the feasible alternating
parabolas, the zero-height trial, and the independent scale inequality. -/
theorem cheap {p : ℝ → ℝ} {R B : ℝ} (hp : Continuous p)
    (hn : ∀ t ≥ 0, 0 ≤ p t) (hy : Summable (fun j : ℕ => p ((j:ℝ)+1)))
    (hu : ∀ (j : ℕ) t, t ∈ Set.Icc (0:ℝ) 1 →
      p ((j:ℝ)+t) ≤ (1-t)*p j + t*p (j+1))
    (hw : (∑' i, mass p (2*i)) - (∑' i, mass p (2*i+1)) ≤ R)
    (hB : B ≤ ∑' i, mass p i)
    (hs : (∑' i : ℕ, p ((i:ℝ)+1)) ≤ 32*R) :
    B ≤ R + (∑' i : ℕ, p ((i:ℝ)+1))/12 ∧ B ≤ 11*R/3 ∧ B ≤ 17*R := by
  have v := alternating (masses hp hn hy hu) hy (fun i => by
    simpa only [Nat.cast_add,Nat.cast_one] using chord hp (2*i+1) (hu (2*i+1))) hw
  have hs' : 0 ≤ ∑' i : ℕ, p ((i:ℝ)+1) := tsum_nonneg (fun i => hn _ (by positivity))
  exact ⟨hB.trans v, by linarith only [hB,v,hs], by linarith only [hB,v,hs,hs']⟩

#print axioms weighted
#print axioms chord
#print axioms parts
#print axioms odd_cost
#print axioms alternating
#print axioms masses
#print axioms cheap
end
end Periodic.Cheap
