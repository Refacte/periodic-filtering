import Risk
import Cap

open MeasureTheory
namespace Periodic.Moments
noncomputable section

def weights (M Q : ℕ → ℝ) (j : ℕ) :=
  M j + 2 * Q j - Q (j-1) - Q (j+1)

def first (f : ℕ → ℝ) (j : ℕ) := (j:ℝ) * f j

theorem left {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) (hz : f 0 = 0) :
    HasSum (fun j => f (j-1)) a := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [hz] using h

theorem right {f : ℕ → ℝ} {a : ℝ} (h : HasSum f a) (hz : f 0 = 0) :
    HasSum (fun j => f (j+1)) a := by
  simpa [hz] using (hasSum_nat_add_iff' 1).2 h

theorem preserve_mass {M Q : ℕ → ℝ} {m : ℝ} (h : HasSum M m)
    (hz : Q 0 = 0) (hq : Summable Q) :
    HasSum (weights M Q) m := by
  have hq' := hq.hasSum
  have e := (((h.add (hq'.mul_left 2)).sub (left hq' hz)).sub (right hq' hz))
  rw [show m + 2 * (∑' i, Q i) - (∑' i, Q i) - (∑' i, Q i) = m by ring] at e
  exact e

theorem preserve_first {M Q : ℕ → ℝ} {m : ℝ} (h : HasSum (first M) m)
    (hz : Q 0 = 0) (hq : Summable Q) (hq1 : Summable (first Q)) :
    HasSum (first (weights M Q)) m := by
  have z : first Q 0 = 0 := by simp [first]
  have l := (left hq1.hasSum z).add (left hq.hasSum hz)
  have r := (right hq1.hasSum z).sub (right hq.hasSum hz)
  have e := ((h.add (hq1.hasSum.mul_left 2)).sub l).sub r
  rw [show m + 2 * (∑' i, first Q i) - ((∑' i, first Q i) + (∑' i, Q i)) -
    ((∑' i, first Q i) - (∑' i, Q i)) = m by ring] at e
  apply e.congr_fun
  intro j
  cases j with
  | zero => simp [first,hz]
  | succ i =>
    simp only [first,weights,Nat.succ_sub_one,Nat.cast_succ]
    ring

theorem affine {M Q : ℕ → ℝ} {m : ℝ} (h : HasSum M 1) (h1 : HasSum (first M) m)
    (hz : Q 0 = 0) (hq : Summable Q) (hq1 : Summable (first Q)) (a b : ℝ) :
    HasSum (fun j => weights M Q j * (a + b * (j:ℝ))) (a + b*m) := by
  have e := ((preserve_mass h hz hq).mul_left a).add
    ((preserve_first h1 hz hq hq1).mul_left b)
  rw [mul_one] at e
  apply e.congr_fun
  intro j
  unfold first
  ring

theorem risk_of_weights {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {M Q : ℕ → ℝ} {K : X → ℝ} {A : ℝ} (h : HasSum M 1)
    (hz : Q 0 = 0) (hq : Summable Q) (hK : Integrable K μ) (hA : 0 ≤ A) :
    IsGreatest (Risk.reachable μ K (weights M Q) A)
      (A + ((∫ x, |K x| ∂μ) + 2*A*Risk.penalty (weights M Q))) :=
  Risk.peano_risk hK (preserve_mass h hz hq) hA

theorem capped_weights {p M : ℕ → ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∀ i, 0 ≤ M i)
    (h : p 1 = 0) (j : ℕ) : 0 ≤ weights M (Cap.tail p M) j := by
  cases j with
  | succ i => exact Cap.positive_taps hp hm i
  | zero =>
    have w : Cap.tail p M 1 = 0 := by
      unfold Cap.tail
      rw [Cap.capped (by rw [h]; linarith [hm (1-1)]) (by rw [h]; linarith [hm (1+1)])]
      rw [h,mul_zero]
    have u : 0 ≤ Cap.tail p M 0 := Cap.nonneg (hp _) (hm _) (hm _)
    change 0 ≤ M 0 + 2 * Cap.tail p M 0 - Cap.tail p M 0 - Cap.tail p M 1
    linarith [hm 0]

theorem capped_assembly {ι : Type*} (s : Finset ι) (p M : ι → ℕ → ℝ)
    (hp : ∀ i j, 0 ≤ p i j) (hm : ∀ i j, 0 ≤ M i j)
    (h : ∀ i, p i 1 = 0) (b : ℕ → ℝ) (j : ℕ) :
    Risk.loss (b j + ∑ i ∈ s, weights (M i) (Cap.tail (p i) (M i)) j) ≤ Risk.loss (b j) := by
  have w : 0 ≤ ∑ i ∈ s, weights (M i) (Cap.tail (p i) (M i)) j :=
    Finset.sum_nonneg fun i _ => capped_weights (hp i) (hm i) (h i) j
  exact max_le_max (neg_le_neg (le_add_of_nonneg_right w)) le_rfl

#print axioms left
#print axioms right
#print axioms preserve_mass
#print axioms preserve_first
#print axioms affine
#print axioms risk_of_weights
#print axioms capped_weights
#print axioms capped_assembly
end
end Periodic.Moments
