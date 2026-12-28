import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace Filter123.Euler
open Finset Filter Topology

noncomputable def ratio (m : ℝ) : ℝ := (m-11)*(m-12)/((m-5)*(m-6))

theorem controls (m : ℝ) (hm : 245 ≤ m) :
    0 ≤ m * ratio m ∧ m * ratio m < m - 12 := by
  have hi : 0 < (m-5)*(m-6) := mul_pos (by linarith) (by linarith)
  unfold ratio
  constructor
  · exact mul_nonneg (by linarith) (div_nonneg (mul_nonneg (by linarith) (by linarith)) hi.le)
  · rw [← mul_div_assoc, div_lt_iff₀ hi]
    linarith

-- The two endpoint terms telescope separately along each parity.
theorem step (m q y u r : ℝ) (h0 : 0 ≤ m*q) (h1 : m*q ≤ m-12)
    (hr : r = m/2 * (y-q*u)) :
    121*y^2 + 11*((m-10)*y^2 - (m-12)*u^2) ≤ 4*r^2 := by
  have hl : 22*y^2 + (m-10)*y^2 - (m-12)*u^2 ≤ 4*y*r := by
    rw [hr]
    linarith [mul_nonneg h0 (sq_nonneg (y-u)),
      mul_le_mul_of_nonneg_right h1 (add_nonneg (sq_nonneg y) (sq_nonneg u))]
  linarith [sq_nonneg (2*r-11*y)]

-- y i represents Xi - h at 243+i. r i represents the forcing at 245+i.
theorem finite (y r : ℕ → ℝ) (h0 : y 0 = 0) (h1 : y 1 = 0)
    (hr : ∀ i : ℕ, r i = (i+245:ℝ)/2 * (y (i+2) - ratio (i+245) * y i)) (n : ℕ) :
    121*(∑ i ∈ range n, y (i+2)^2) +
      11*(((n:ℝ)+233)*y n^2 + ((n:ℝ)+234)*y (n+1)^2) ≤
      4*(∑ i ∈ range n, r i^2) := by
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    obtain ⟨ha,hb⟩ := controls (n+245) (le_add_of_nonneg_left (Nat.cast_nonneg n))
    have hs := step _ _ _ _ _ ha hb.le (hr n)
    rw [sum_range_succ, sum_range_succ, Nat.cast_succ]
    change 121*((∑ i ∈ range n, y (i+2)^2) + y (n+2)^2) +
      11*(((n:ℝ)+1+233)*y (n+1)^2 + ((n:ℝ)+1+234)*y (n+2)^2) ≤ _
    linarith

theorem infinite (y r : ℕ → ℝ) (h0 : y 0 = 0) (h1 : y 1 = 0)
    (hr : ∀ i : ℕ, r i = (i+245:ℝ)/2 * (y (i+2) - ratio (i+245) * y i))
    (hs : Summable fun i => r i ^ 2) :
    (Summable fun i => y (i+2) ^ 2) ∧
    Real.sqrt (∑' i, y (i+2) ^ 2) ≤ 2/11 * Real.sqrt (∑' i, r i ^ 2) := by
  have cut (n : ℕ) : (∑ i ∈ range n, y (i+2)^2) ≤ (4/121)*(∑ i ∈ range n, r i^2) := by
    have tail : 0 ≤ 11*(((n:ℝ)+233)*y n^2 + ((n:ℝ)+234)*y (n+1)^2) := by positivity
    linarith [finite y r h0 h1 hr n]
  have ht := hs.hasSum.tendsto_sum_nat.const_mul (4/121)
  obtain ⟨M,hM⟩ := ht.bddAbove_range
  have sy := summable_of_sum_range_le (fun i => sq_nonneg (y (i+2)))
    (fun n => (cut n).trans (hM (Set.mem_range_self n)))
  refine ⟨sy, ?_⟩
  have h := le_of_tendsto_of_tendsto' sy.hasSum.tendsto_sum_nat ht cut
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (tsum_nonneg (fun i => sq_nonneg (r i)))]
  linarith

#print axioms controls
#print axioms step
#print axioms finite
#print axioms infinite

open MeasureTheory
noncomputable def form (d : ℕ → ℝ) (v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, v i * v j * d (i.val + j.val)

theorem moment (d : ℕ → ℝ) (v : Fin 4 → ℝ) (μ : Measure ℝ)
    (hi : ∀ n : ℕ, Integrable (fun x : ℝ => x^n) μ)
    (hd : ∀ n : ℕ, d n = ∫ x : ℝ, x^n ∂μ) :
    0 ≤ form d v := by
  let f (i j : Fin 4) (x : ℝ) := v i * v j * x^(i.val + j.val)
  have hh (i j : Fin 4) : Integrable (f i j) μ :=
    (hi (i.val + j.val)).const_mul (v i * v j)
  have he : form d v = ∫ x : ℝ, ∑ i : Fin 4, ∑ j : Fin 4, f i j x ∂μ := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hh i j))]
    unfold form
    apply sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hh i j)]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [integral_const_mul, hd]
  rw [he]
  apply integral_nonneg
  intro x
  have hid : (∑ i : Fin 4, ∑ j : Fin 4, f i j x) = (∑ i : Fin 4, v i*x^i.val)^2 := by
    rw [sq, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [pow_add]
    ring
  change 0 ≤ ∑ i : Fin 4, ∑ j : Fin 4, f i j x
  rw [hid]
  exact sq_nonneg _

theorem obstruction (d g : ℕ → ℝ) (v w : Fin 4 → ℝ)
    (hv : form d v < 0) (hw : form d w < 0)
    (hgv : 0 < form g v) (hgw : form g w < 0) (t : ℝ) :
    ¬ ∃ μ : Measure ℝ, (∀ n : ℕ, Integrable (fun x : ℝ => x^n) μ) ∧
      (∀ n : ℕ, d n + t*g n = ∫ x : ℝ, x^n ∂μ) := by
  rintro ⟨μ, hi, hd⟩
  have bound (z : Fin 4 → ℝ) : 0 ≤ form d z + t * form g z := by
    have h := moment (fun n => d n + t*g n) z μ hi hd
    have he : form (fun n => d n + t*g n) z = form d z + t * form g z := by
      unfold form
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rwa [he] at h
  rcases le_total t 0 with h|h
  · linarith [bound v, mul_nonpos_of_nonpos_of_nonneg h hgv.le]
  · linarith [bound w, mul_nonpos_of_nonneg_of_nonpos h hgw.le]

#print axioms moment
#print axioms obstruction
end Filter123.Euler
