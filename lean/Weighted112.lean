import Parity111
noncomputable section
namespace Filter112.Weighted
set_option maxHeartbeats 2000000

theorem arc (k d w : ℝ) (hk : 0 < k) (hd : 0 < d) (hw : w ≤ k*d/4) :
    Real.exp (w-k*d/2) ≤ 64/(k*d)^2 := by
  have h := Real.exp_le_exp.mpr (show w-k*d/2 ≤ -(k*d/8+k*d/8) by linarith)
  rw [Real.exp_neg, Real.exp_add, ← pow_two, ← one_div] at h
  apply h.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : k*d / 8 ≤ Real.exp (k*d/8) := by linarith [Real.add_one_le_exp (k*d/8)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  linarith

theorem weighted (k d w T : ℝ) (hk : 0 < k) (hd : 0 < d) (hw : w ≤ k*d/4) :
    32*T/k^2 + Real.exp (w-k*d/2) ≤ (32*T+64/d^2)/k^2 := by
  apply (add_le_add le_rfl (arc k d w hk hd hw)).trans
  apply le_of_eq
  ring

theorem fromWeightedSlits (B : ℕ → ℝ) (A K L T d w : ℝ) (N : ℕ)
    (hA : 0 < A) (hK : 0 ≤ K) (hL : K < L) (hd : 0 < d) (hN : 1 ≤ N)
    (threshold : w ≤ (N:ℝ)*d/4)
    (budget : 32*T+64/d^2 < (N:ℝ)*(L-K))
    (bound : ∀ k ≥ N, |A^k*B (k+1)/(k.factorial:ℝ) - (K-(-1:ℝ)^k*L)/(k:ℝ)| ≤
      32*T/(k:ℝ)^2 + Real.exp (w-(k:ℝ)*d/2)) :
    ∀ n ≥ N+1, 0 < (-1:ℝ)^n*B n := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hk : N ≤ k := by omega
  have hm : (N:ℝ) ≤ k := by exact_mod_cast hk
  have hv : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hw : w ≤ (k:ℝ)*d/4 := by nlinarith
  have hb : (32*T+64/d^2)/(k:ℝ)^2 < (L-K)/(k:ℝ) := by
    rw [pow_two (k:ℝ), div_mul_eq_div_div, div_lt_div_iff_of_pos_right hv, div_lt_iff₀ hv]
    nlinarith
  have e := abs_lt.mp (((bound k hk).trans (weighted k d w T hv hd hw)).trans_lt hb)
  have hc := Filter111.Parity.character k
  have hw' : (-1:ℝ)^k = 1 ∨ (-1:ℝ)^k = -1 :=
    eq_or_eq_neg_of_sq_eq_sq _ _ (by nlinarith)
  rw [pow_succ]
  rcases hw' with h|h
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

#print axioms arc
#print axioms weighted
#print axioms fromWeightedSlits
end Filter112.Weighted
end
