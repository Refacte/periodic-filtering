import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter94.Cascade94
open Finset
set_option maxHeartbeats 1200000

/- Products of unit-shift factors. The outer factor has index b. -/
def cascade (z : ℝ) (b : ℕ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f, i => f i
  | d+1, f, i => cascade z (b+1) d f (i+1) - z^b * cascade z (b+1) d f i

theorem zeroHistory (z : ℝ) (d b : ℕ) (f : ℕ → ℝ)
    (h : ∀ i, i ≤ d → f i = 0) : cascade z b d f 0 = 0 := by
  suffices k : ∀ j c i : ℕ, i+j ≤ d → cascade z c j f i = 0 from k d b 0 (by omega)
  intro j
  induction j with
  | zero => exact fun _ i hi => h i hi
  | succ j ih =>
    intro c i hi
    rw [cascade, ih _ _ (by omega), ih _ _ (by omega), mul_zero, sub_zero]

theorem geometric (z x : ℝ) (b d i : ℕ) :
    cascade z b d (fun j => x^j) i =
      (∏ j ∈ range d, (x-z^(b+j))) * x^i := by
  induction d generalizing b i with
  | zero => simp [cascade]
  | succ d ih =>
    rw [cascade, ih, ih, prod_range_succ', pow_succ x]
    have ep : (∏ j ∈ range d, (x-z^(b+(j+1)))) = ∏ j ∈ range d, (x-z^(b+1+j)) := by
      apply prod_congr rfl
      intro j _
      rw [show b+(j+1) = b+1+j by omega]
    rw [ep, Nat.add_zero]
    ring

theorem kills (z : ℝ) (n d i : ℕ) (hn : n < d) :
    cascade z 0 d (fun j => (z^n)^j) i = 0 := by
  rw [geometric, prod_eq_zero (mem_range.mpr hn) (by simp), zero_mul]

theorem factorBound {z : ℝ} (hz : |z| ≤ 1) (n d : ℕ) (hn : d ≤ n) :
    |∏ j ∈ range d, (z^n - z^j)| ≤ 2^d * |z|^(∑ j ∈ range d, j) := by
  rw [Finset.abs_prod]
  calc
    _ ≤ ∏ j ∈ range d, 2*|z|^j := by
      refine prod_le_prod (fun _ _ => abs_nonneg _) ?_
      intro j hj
      have h : |z|^n ≤ |z|^j :=
        pow_le_pow_of_le_one (abs_nonneg _) hz (by have := mem_range.mp hj; omega)
      have w := abs_sub (z^n) (z^j)
      rw [abs_pow, abs_pow] at w
      linarith
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum]

theorem stableStep {u : ℕ → ℝ} {a μ C : ℝ} (hc : 0 ≤ C)
    (ha : |a| ≤ μ) (hm : μ < 1) (h0 : u 0 = 0)
    (h : ∀ i, |u (i+1) - a * u i| ≤ C) (i : ℕ) :
    |u i| ≤ C / (1-μ) := by
  have hp : 0 < 1-μ := by linarith
  induction i with
  | zero => rw [h0, abs_zero]; positivity
  | succ i ih =>
    calc
      _ ≤ |u (i+1) - a * u i| + |a| * |u i| := by
        rw [← abs_mul]
        simpa using abs_add_le (u (i+1) - a*u i) (a*u i)
      _ ≤ C + μ * (C / (1-μ)) :=
        add_le_add (h i) (mul_le_mul ha ih (abs_nonneg _) ((abs_nonneg a).trans ha))
      _ = _ := by field_simp; ring

theorem summingStep {u : ℕ → ℝ} {μ C : ℝ} (hc : 0 ≤ C)
    (hμ : 0 ≤ μ) (hm : μ < 1) (h0 : u 0 = 0)
    (h : ∀ i, |u (i+1) - u i| ≤ C * μ^i) (i : ℕ) :
    |u i| ≤ C / (1-μ) := by
  have hp : 0 < 1-μ := by linarith
  suffices t : |u i| ≤ C*(1-μ^i)/(1-μ) by
    apply t.trans
    apply div_le_div_of_nonneg_right _ hp.le
    nlinarith [mul_nonneg hc (pow_nonneg hμ i)]
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    have eq : C * μ^i + C * (1-μ^i)/(1-μ) = C*(1-μ^(i+1))/(1-μ) := by
      rw [pow_succ]; field_simp; ring
    rw [← eq]
    exact le_trans (by simpa using abs_add_le (u (i+1) - u i) (u i))
      (add_le_add (h i) ih)

theorem stableChain {z C : ℝ} (hc : 0 ≤ C) (hz : |z| < 1) (b d : ℕ)
    (hb : 1 ≤ b) (f : ℕ → ℝ) (h0 : ∀ j, j < d → f j = 0)
    (h : ∀ i, |cascade z b d f i| ≤ C) (i : ℕ) :
    |f i| ≤ C / (1-|z|)^d := by
  induction d generalizing b C with
  | zero => simpa [cascade] using h i
  | succ d ih =>
    have hp : 0 < 1-|z| := by linarith
    have ha : |z^b| ≤ |z| := by
      rw [abs_pow]
      simpa using pow_le_pow_of_le_one (abs_nonneg z) hz.le hb
    have hv := stableStep hc ha hz
      (zeroHistory z d (b+1) f (fun j hj => h0 j (by omega))) h
    have hh := ih (div_nonneg hc hp.le) (b+1) (by omega)
      (fun j hj => h0 j (by omega)) hv
    convert hh using 1
    rw [pow_succ]; field_simp

theorem allOrders {z C : ℝ} (hc : 0 ≤ C) (hz : |z| < 1) (d : ℕ)
    (f : ℕ → ℝ) (h0 : ∀ j, j < d+1 → f j = 0)
    (h : ∀ i, |cascade z 0 (d+1) f i| ≤ C * |z|^i) (i : ℕ) :
    |f i| ≤ C / (1-|z|)^(d+1) := by
  simp only [cascade, pow_zero, one_mul, zero_add] at h
  have hv := summingStep hc (abs_nonneg z) hz
    (zeroHistory z d 1 f (fun j hj => h0 j (by omega))) h
  have hh := stableChain (div_nonneg hc (sub_nonneg.mpr hz.le)) hz 1 d
    (by omega) f (fun j hj => h0 j (by omega)) hv i
  have hp : 0 < 1-|z| := by linarith
  convert hh using 1
  rw [pow_succ]; field_simp

#print axioms zeroHistory
#print axioms geometric
#print axioms kills
#print axioms factorBound
#print axioms stableStep
#print axioms summingStep
#print axioms stableChain
#print axioms allOrders

end Filter94.Cascade94
end
