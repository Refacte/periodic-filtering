import CriticalChains
namespace Periodic.QuarticWeight
open Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {u d x v c : ℝ} {i j k : ℕ}

/-- The twelve powers come from the first permitted weight, independently
    of the number of spatial derivatives. -/
theorem power (hx : |x| ≤ u) (hu : u ≤ d) (hd : 0 < d)
    (hw : 22 ≤ i + 2*j) (hk : j+k ≤ 4) :
    |x|^(i-k) ≤ d^(i+2*j-10)*u^(10-2*j-k)*(u/d)^12 := by
  have hp := (abs_nonneg x).trans hx
  apply (pow_le_pow_left₀ (abs_nonneg x) hx (i-k)).trans
  rw [show i-k = (i+2*j-22)+(10-2*j-k)+12 by omega,pow_add,pow_add,
      show i+2*j-10 = i+2*j-22+12 by omega,pow_add,div_pow]
  calc
    _ ≤ d^(i+2*j-22)*u^(10-2*j-k)*u^12 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hp hu _) (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem low (hx : |x| ≤ u) (hu : u ≤ d) (hd : 0 < d)
    (hw : c ≠ 0 → 22 ≤ i+2*j) (hk : j+k ≤ 4) :
    |c*x^(i-k)| ≤ |c| *d^(i+2*j-10) * (u^(10-2*j-k)*(u/d)^12) := by
  by_cases h : c = 0
  · simp [h]
  rw [abs_mul,abs_pow,mul_assoc |c|,← mul_assoc (d^_)]
  exact mul_le_mul_of_nonneg_left (power hx hu hd (hw h) hk) (abs_nonneg _)

theorem finite {a : ℕ → ℝ} (hx : |x| ≤ u) (hu : u ≤ d) (hd : 0 < d)
    (hw : ∀ i, a i ≠ 0 → 22 ≤ i+2*j) (hk : j+k ≤ 4) (n : ℕ) :
    |∑ i ∈ range n, a i*x^(i-k)| ≤
    (∑ i ∈ range n, |a i| *d^(i+2*j-10)) * (u^(10-2*j-k)*(u/d)^12) := by
  rw [sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => low hx hu hd (hw i) hk)

theorem series {a : ℕ → ℝ} {Y D : ℝ} (hx : |x| ≤ u) (hu : u ≤ d) (hd : 0 < d)
    (hw : ∀ i, a i ≠ 0 → 22 ≤ i+2*j) (hk : j+k ≤ 4)
    (hy : Tendsto (fun n => ∑ i ∈ range n, a i*x^(i-k)) atTop (𝓝 Y))
    (hm : ∀ n, (∑ i ∈ range n, |a i| *d^(i+2*j-10)) ≤ D) :
    |Y| ≤ D*u^(10-2*j-k)*(u/d)^12 := by
  rw [mul_assoc]
  have hp := (abs_nonneg x).trans hx
  apply le_of_tendsto hy.abs
  exact Eventually.of_forall fun n => (finite hx hu hd hw hk n).trans
    (mul_le_mul_of_nonneg_right (hm n) (by positivity))

theorem high (hx : |x| ≤ u) (hu : u ≤ d) (hv : 0 ≤ v) (hv' : v ≤ 1/10)
    (hi : 2 ≤ i) (hj : 4 ≤ j) :
    |c*x^i*v^j| ≤ |c| *d^(i-2)*(1/10:ℝ)^(j-4)*u^2*v^4 := by
  have hp := (abs_nonneg x).trans hx
  have hd := hp.trans hu
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hv]
  have ha : |x|^i ≤ d^(i-2)*u^2 := by
    calc
      _ = |x|^(i-2)*|x|^2 := by rw [← pow_add,Nat.sub_add_cancel hi]
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (abs_nonneg x) (hx.trans hu) _)
        (pow_le_pow_left₀ (abs_nonneg x) hx _) (by positivity) (by positivity)
  have hb : v^j ≤ (1/10:ℝ)^(j-4)*v^4 := by
    calc
      _ = v^(j-4)*v^4 := by rw [← pow_add,Nat.sub_add_cancel hj]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hv' _) (by positivity)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb
    (by positivity) (by positivity)).trans_eq (by ring)

theorem short (hx : |x| ≤ u) (hu : u ≤ d) (hv : 0 ≤ v) (hv' : v ≤ 1/10)
    (hi : i < 2) (hw : c ≠ 0 → 22 ≤ i+2*j) :
    |c*x^i*v^j| ≤ |c| *d^i*(1/10:ℝ)^(j-5)*v*v^4 := by
  by_cases h : c = 0
  · simp [h]
  have hj : 5 ≤ j := by have := hw h; omega
  have hd := (abs_nonneg x).trans (hx.trans hu)
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg hv]
  have hb : v^j ≤ (1/10:ℝ)^(j-5)*v^5 := by
    calc
      _ = v^(j-5)*v^5 := by rw [← pow_add,Nat.sub_add_cancel hj]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hv' _) (by positivity)
  have ha := pow_le_pow_left₀ (abs_nonneg x) (hx.trans hu) i
  exact (mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb
    (by positivity) (by positivity)).trans_eq (by ring)

#print axioms power
#print axioms low
#print axioms finite
#print axioms series
#print axioms high
#print axioms short
end
end Periodic.QuarticWeight

