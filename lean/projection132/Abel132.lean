import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
open Finset

namespace Filter132.Abel

/- x i is a signed tail including i, p i a normalized projected row. -/
theorem telescope (x p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, p i * (x i - x (i+1))) + p n * x n =
    p 0*x 0 + ∑ i ∈ range n, (p (i+1)-p i) * x (i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih

theorem mass (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (p (i+1)-p i)) = p n - p 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    ring

theorem signed_tail (x p : ℕ → ℝ) (n : ℕ) (M : ℝ)
    (h : ∀ i < n, p i ≤ p (i+1)) (u : ∀ i < n, x (i+1) ≤ M) :
    (∑ i ∈ range n, p i*(x i-x (i+1))) + p n * x n
        ≤ p 0*x 0 + (p n - p 0)*M := by
  rw [telescope, ← mass, sum_mul]
  apply add_le_add le_rfl
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (u i (mem_range.mp hi))
    (sub_nonneg.mpr (h i (mem_range.mp hi)))

theorem affine_row (x p : ℕ → ℝ) (n : ℕ) (c : ℝ) :
    p n*c - ((∑ i ∈ range n, p i*(x i-x (i+1))) + p n * x n) =
    p 0*(c-x 0) + ∑ i ∈ range n, (p (i+1)-p i) * (c-x (i+1)) := by
  rw [telescope, show (∑ i ∈ range n, (p (i+1)-p i) * (c-x (i+1))) =
    (p n - p 0)*c - ∑ i ∈ range n, (p (i+1)-p i)*x (i+1) by
      simp_rw [mul_sub]; rw [sum_sub_distrib, ← sum_mul, mass]]
  ring

noncomputable def bad (x : ℝ) := max 0 (-x)

theorem convex_support {x y : ℝ} :
    bad x ^ 2 - 2 * bad x * (y-x) ≤ bad y ^ 2 := by
  have h : -y ≤ bad y := le_max_right _ _
  by_cases hx : 0 ≤ -x
  · rw [show bad x = -x from max_eq_right hx]
    nlinarith [sq_nonneg (bad y + x)]
  · rw [show bad x = 0 from max_eq_left (le_of_not_ge hx)]
    nlinarith [sq_nonneg (bad y)]

theorem jensen {ι : Type} (s : Finset ι) (p x : ι → ℝ) (v : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i = 1)
    (hv : ∑ i ∈ s, p i*x i = v) :
    bad v ^ 2 ≤ ∑ i ∈ s, p i * bad (x i)^2 := by
  have hh : ∑ i ∈ s, p i * (bad v ^ 2 - 2 * bad v * (x i - v))
      ≤ ∑ i ∈ s, p i * bad (x i)^2 :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left convex_support (hp i hi)
  have hz : ∑ i ∈ s, p i*(x i-v) = 0 := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hm, hv, one_mul, sub_self]
  simp_rw [mul_sub (p _) (bad v ^ 2), mul_left_comm (p _) (2 * bad v)] at hh
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, hz, hm, one_mul, mul_zero, sub_zero] at hh
  exact hh

theorem block {ι κ : Type} (s : Finset ι) (r : Finset κ) (p : ι → ℝ)
    (w v : κ → ℝ) (x : ι → κ → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ k ∈ r, 0 ≤ w k)
    (hm : ∑ i ∈ s, p i = 1)
    (hv : ∀ k ∈ r, ∑ i ∈ s, p i*x i k = v k) :
    ∑ k ∈ r, w k * bad (v k)^2 ≤ ∑ i ∈ s, p i * ∑ k ∈ r, w k * bad (x i k)^2 := by
  calc
    _ ≤ ∑ k ∈ r, w k * ∑ i ∈ s, p i * bad (x i k)^2 :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (jensen s p (fun i => x i k) (v k) hp hm (hv k hk)) (hw k hk)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem ratio {a b p q t : ℝ} (hp : 0 < p) (hq : 0 < q) (ha : 0 < a)
    (hu : q/p ≤ b/a) (hl : b/a ≤ (1+t)*(q/p)) :
    a/p ≤ b/q ∧ b/q ≤ (1+t)*(a/p) := by
  constructor
  · apply (div_le_div_iff₀ hp hq).mpr
    rw [mul_comm a]
    exact (div_le_div_iff₀ hp ha).mp hu
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hq hp).mpr
    rw [← mul_div_assoc] at hl
    rw [mul_right_comm]
    exact (div_le_div_iff₀ ha hp).mp hl

theorem budget {m a b : ℝ} (hm : 0 ≤ m) (ht : m ≤ 2161/1000000)
    (ha : a ≤ 49/100) (hb : b ≤ 5) : (1-m)*a + m*b ≤ 4095/8192 := by
  have u := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-m by linarith)
  have v := mul_le_mul_of_nonneg_left hb hm
  linarith

#print axioms telescope
#print axioms mass
#print axioms signed_tail
#print axioms affine_row
#print axioms convex_support
#print axioms jensen
#print axioms block
#print axioms ratio
#print axioms budget
theorem sub_jensen {ι : Type} (s : Finset ι) (p x : ι → ℝ) (v : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hm : ∑ i ∈ s, p i ≤ 1)
    (hv : ∑ i ∈ s, p i*x i = v) :
    bad v ^ 2 ≤ ∑ i ∈ s, p i * bad (x i)^2 := by
  have hh : ∑ i ∈ s, p i * (bad v ^ 2 - 2 * bad v * (x i - v))
      ≤ ∑ i ∈ s, p i * bad (x i)^2 :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left convex_support (hp i hi)
  have hz : ∑ i ∈ s, p i*(x i-v) = v - (∑ i ∈ s, p i)*v := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hv]
  simp_rw [mul_sub (p _) (bad v ^ 2), mul_left_comm (p _) (2 * bad v)] at hh
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, hz] at hh
  have hz0 : bad v * v = - bad v ^ 2 := by
    by_cases he : 0 ≤ -v
    · rw [show bad v = -v from max_eq_right he]; ring
    · rw [show bad v = 0 from max_eq_left (le_of_not_ge he)]; ring
  apply le_trans _ hh
  have ht := mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg (bad v))
  linear_combination ht - 2 * ((∑ i ∈ s, p i) - 1) * hz0

theorem sub_block {ι κ : Type} (s : Finset ι) (r : Finset κ) (p : ι → ℝ)
    (w v : κ → ℝ) (x : ι → κ → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ k ∈ r, 0 ≤ w k)
    (hm : ∑ i ∈ s, p i ≤ 1)
    (hv : ∀ k ∈ r, ∑ i ∈ s, p i*x i k = v k) :
    ∑ k ∈ r, w k * bad (v k)^2 ≤ ∑ i ∈ s, p i * ∑ k ∈ r, w k * bad (x i k)^2 := by
  calc
    _ ≤ ∑ k ∈ r, w k * ∑ i ∈ s, p i * bad (x i k)^2 :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (sub_jensen s p (fun i => x i k) (v k) hp hm (hv k hk)) (hw k hk)
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => mul_left_comm _ _ _


open Filter Topology

theorem mass_deficit (p : ℕ → ℝ) (hp : Tendsto p atTop (𝓝 1))
    (h : ∀ i : ℕ, p (i+1)-p i ≤ 53/10 * (1/(2453+i) - 1/(2454+i))) :
    1 - p 0 ≤ 2161/1000000 := by
  have aux (n : ℕ) : p n-p 0 ≤ (53/10:ℝ)*(1/2453-1/(2453+n)) := by
    induction n with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, show (2453:ℝ) + (i+1) = 2454 + i by ring]
      linarith [h i]
  apply le_of_tendsto (hp.sub (tendsto_const_nhds (x := p 0)))
  exact Eventually.of_forall fun n => by
    have hn : 0 ≤ 1/((2453:ℝ)+n) := by positivity
    linarith [aux n]

theorem sharp {p : ℕ → ℝ} (hp : Tendsto p atTop (𝓝 1))
    {C : ℝ} (h : ∀ j, p j ≤ C) : 1 ≤ C :=
  le_of_tendsto hp (Eventually.of_forall h)

theorem uniform_mix {κ : Type} (r : Finset κ) (w : κ → ℝ)
    (p : ℕ → ℝ) (x : ℕ → κ → ℝ) (v : κ → ℝ)
    (hw : ∀ k ∈ r, 0 ≤ w k) (hp : ∀ i, 0 ≤ p i)
    (hp1 : ∀ n, ∑ i ∈ range n, p i ≤ 1)
    (hp0 : 1-p 0 ≤ 2161/1000000)
    (h0 : ∑ k ∈ r, w k * bad (x 0 k)^2 ≤ 49/100)
    (h1 : ∀ i : ℕ, ∑ k ∈ r, w k * bad (x (i+1) k)^2 ≤ 5)
    (hv : ∀ k ∈ r, Tendsto (fun n => ∑ i ∈ range (n+1), p i*x i k) atTop (𝓝 (v k))) :
    ∑ k ∈ r, w k * bad (v k)^2 ≤ 4095/8192 := by
  let y := fun n k => ∑ i ∈ range (n+1), p i*x i k
  have hlim : Tendsto (fun n => ∑ k ∈ r, w k * bad (y n k)^2) atTop
        (𝓝 (∑ k ∈ r, w k * bad (v k)^2)) := by
    apply tendsto_finset_sum
    intro k hk
    have hk' : Tendsto (fun n => bad (y n k)) atTop (𝓝 (bad (v k))) :=
      tendsto_const_nhds.max (hv k hk).neg
    exact tendsto_const_nhds.mul (hk'.pow 2)
  apply le_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  apply (sub_block (range (n+1)) r p w (y n) x (fun i _ => hp i) hw
    (hp1 (n+1)) (fun k _ => rfl)).trans
  rw [sum_range_succ']
  have hc := hp1 (n+1)
  rw [sum_range_succ'] at hc
  have hs : ∑ i ∈ range n, p (i+1) * (∑ k ∈ r, w k * bad (x (i+1) k)^2) ≤
      (∑ i ∈ range n, p (i+1))*5 := by
    rw [sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hp (i+1))
  linarith [mul_le_mul_of_nonneg_left h0 (hp 0)]

#print axioms sub_jensen
#print axioms sub_block
#print axioms mass_deficit
#print axioms sharp
#print axioms uniform_mix

end Filter132.Abel
