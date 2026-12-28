import Parity111
import Slit111
noncomputable section
namespace Filter112.Onset
set_option maxHeartbeats 1800000

theorem quadratic (d : ℝ) (hd : 0 ≤ d) (k : ℕ) :
    1 + k*d + (k:ℝ)*(k-1)*d^2/2 ≤ (1+d)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+d)
    have h : 0 ≤ (k:ℝ)*(k-1)*d^3 := by
      by_cases h0 : k = 0
      · simp [h0]
      have hu : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      exact mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    rw [pow_succ (1+d)]
    push_cast
    linarith

theorem cutAndArc (k : ℕ) (hk : 2 ≤ k) (d M C : ℝ)
    (hd : 0 < d) (hM : 0 ≤ M) :
    C*(1/((k:ℝ)-1)-1/(k:ℝ)) + M/(1+d)^k ≤
    (C+2*M/d^2)/((k:ℝ)*(k-1)) := by
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hu : 0 < (k:ℝ)-1 := by linarith
  have hv : 0 < (k:ℝ) := by linarith
  have hq : (k:ℝ)*(k-1)*d^2 ≤ 2*(1+d)^k := by
    linarith [quadratic d hd.le k, show 0 ≤ (k:ℝ)*d by positivity]
  rw [add_div, show 1/((k:ℝ)-1)-1/(k:ℝ) = 1/((k:ℝ)*(k-1)) by field_simp; ring,
    ← mul_div_assoc, mul_one]
  apply add_le_add le_rfl
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hq hM]

-- A single effective threshold. The input is the raw Cauchy-contour inequality.
theorem physicalOnset (B : ℕ → ℝ) (A K L C M d : ℝ) (N : ℕ)
    (hA : 0 < A) (hK : 0 ≤ K) (hL : K < L) (hd : 0 < d) (hM : 0 ≤ M)
    (hN : 3 ≤ N) (budget : C+2*M/d^2 < ((N:ℝ)-2)*(L-K))
    (contour : ∀ k : ℕ, 2 ≤ k →
      |A^k*B (k+1)/(k.factorial:ℝ) - (K-(-1:ℝ)^k*L)/(k:ℝ)| ≤
      C*(1/((k:ℝ)-1)-1/(k:ℝ))+M/(1+d)^k) :
    ∀ n ≥ N, 0 < (-1:ℝ)^n*B n := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : 2 ≤ k := by omega
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hu : 0 < (k:ℝ)-1 := by linarith
  have hv : 0 < (k:ℝ) := by linarith
  have hm : (N:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast hn
  have hb : (C+2*M/d^2)/((k:ℝ)*(k-1)) < (L-K)/(k:ℝ) := by
    rw [div_mul_eq_div_div_swap]
    apply (div_lt_div_iff_of_pos_right hv).mpr
    rw [div_lt_iff₀ hu]
    nlinarith
  have e := abs_lt.mp (((contour k hk).trans (cutAndArc k hk d M C hd hM)).trans_lt hb)
  have hc := Filter111.Parity.character k
  have hw : (-1:ℝ)^k = 1 ∨ (-1:ℝ)^k = -1 :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rw [pow_succ]
  rcases hw with h|h
  · rw [h] at e ⊢
    have ht : A^k*B (k+1)/(k.factorial:ℝ) < 0 := by
      have eq : (K-1*L)/(k:ℝ) = -((L-K)/(k:ℝ)) := by ring
      linarith [e.2]
    have hn' : B (k+1) < 0 := by
      by_contra! h0
      exact (not_lt_of_ge (by positivity)) ht
    linarith
  · rw [h] at e ⊢
    have ht : 0 < A^k*B (k+1)/(k.factorial:ℝ) := by
      have eq : (K- -1*L)/(k:ℝ) = (L-K)/(k:ℝ) + 2*K/(k:ℝ) := by ring
      linarith [e.1, show 0 ≤ 2*K/(k:ℝ) by positivity]
    have hn' : 0 < B (k+1) := by
      by_contra! h0
      exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0) (by positivity))) ht
    linarith

#print axioms quadratic
#print axioms cutAndArc
#print axioms physicalOnset
end Filter112.Onset
end
