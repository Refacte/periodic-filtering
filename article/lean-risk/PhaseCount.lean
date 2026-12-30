import PhaseGame
namespace Periodic.PhaseCount
open Finset Real PhaseAngle PhaseGame
noncomputable section
set_option maxHeartbeats 1700000
variable {p q s : ℝ} {n k i m : ℕ} {u : ℕ → ℝ}

theorem grows (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hc : chain n p q s u)
    (hi : i < n+1) : u i < u (i+1) := by
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2*p*q)
  rw [hc.2.2.1 i hi]
  positivity

theorem below_end (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hc : chain n p q s u)
    (hi : i ≤ n+1) : u i ≤ q := by
  induction hi using Nat.decreasingInduction with
  | self => exact hc.2.1.le
  | of_succ i hi ih => exact (grows hp hq hs hc hi).le.trans ih

/-- Once the centered correction reaches 4p, the height in units of 2p
at least squares at every further step. -/
theorem escape (hp : 0 < p) (hq : 0 < q) (hc : chain n p q s u)
    (hi : i+k ≤ n+1) (hu : 4*p ≤ u i) :
    2*p*(2:ℝ)^(2^k : ℕ) ≤ u (i+k) := by
  induction k with
  | zero => simpa using (show 2*p*2 ≤ u i by linarith)
  | succ k ih =>
    have hk : i+k < n+1 := hi
    have step := hc.2.2.1 (i+k) hk
    have h := ih hk.le
    let a := (2:ℝ)^(2^k : ℕ)
    have hpos : 0 < a := by unfold a; positivity
    have hw : 2*p*a ≤ u (i+k) := h
    have hl : 0 ≤ u (i+k) := le_trans (by positivity) hw
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hq.le
    have w : 0 ≤ 2*p*q*u (i+k) := by positivity
    rw [pow_succ (2:ℕ) k, pow_mul, ← Nat.add_assoc]
    change 2*p*a^2 ≤ u (i+k+1)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*p*q)
    nlinarith only [v,w,step,sq_nonneg s,mul_nonneg hp.le (sq_nonneg (u (i+k+1)))]

theorem bulk (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : p ≤ q)
    (hcut : q < 2*p*(2:ℝ)^(2^k : ℕ)) (hi : i+k ≤ n+1) (hj : i < n+1) :
    den p q (u i) (u (i+1)) ≤ 6*p*q := by
  have h : u i ≤ 4*p := by
    by_contra! z
    exact hcut.not_ge ((escape hp hq hc hi z.le).trans (below_end hp hq hs hc hi))
  have m := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hsmall)
  have v := mul_le_mul_of_nonneg_left (grows hp hq hs hc hj).le hp.le
  have E : den p q (u i) (u (i+1)) = 2*p*q + (q-p)*u i-p*(u (i+1)-u i) := by
    unfold den
    linear_combination (u (i+1)-u i)/2*hpq
  rw [E]
  nlinarith only [m,v,sq_nonneg p]

theorem budget (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : p ≤ q)
    (hcut : q < 2*p*(2:ℝ)^(2^k : ℕ)) (hb : m+k ≤ n+1) :
    (m:ℝ)*arctan (s/(6*p*q)) < π := by
  have hd : 0 < p*q/2 := by positivity
  have d i (hi : i < n+1) := hd.trans_le (hc.2.2.2 i hi).1
  have hz := (sums hp hq hpq hs hc.1 hc.2.1 d hc.2.2.1).1
  have hl : m ≤ n+1 := by omega
  calc
    _ = ∑ _i ∈ range m, arctan (s/(6*p*q)) := by rw [sum_const,card_range,nsmul_eq_mul]
    _ ≤ ∑ i ∈ range m, angle p q s (u i) (u (i+1)) := by
      apply sum_le_sum
      intro i hi
      have he := mem_range.mp hi
      have hj := he.trans_le hl
      exact arctan_mono (div_le_div_of_nonneg_left hs.le (d i hj)
        (bulk hp hq hpq hs hc hsmall hcut (by omega) hj))
    _ ≤ ∑ i ∈ range (n+1), angle p q s (u i) (u (i+1)) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hl)
      intro i hi _
      exact (arctan_pos.mpr (div_pos hs (d i (mem_range.mp hi)))).le
    _ < π := by
      rw [hz]
      exact sub_lt_self _ (add_pos (arctan_pos.mpr (div_pos hs hp)) (arctan_pos.mpr (div_pos hs hq)))

theorem uniform_upper (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : p ≤ q)
    (hcut : q < 2*p*(2:ℝ)^(2^k : ℕ)) (hb : m+k ≤ n+1) (hm : 2 < m) :
    s/(p*q) < 6*tan (π/m) := by
  have mc : (2:ℝ) < m := by exact_mod_cast hm
  have mh : (0:ℝ) < m := by linarith
  have hπ : π/m < π/2 := div_lt_div_of_pos_left pi_pos (by norm_num) mc
  have hu := budget hp hq hpq hs hc hsmall hcut hb
  have hu' : s/(6*p*q) < tan (π/m) := by
    apply arctan_lt_arctan_iff.mp
    rw [arctan_tan (by linarith [pi_pos,div_pos pi_pos mh]) hπ, lt_div_iff₀ mh, mul_comm]
    exact hu
  rw [show s/(p*q) = 6*(s/(6*p*q)) by ring]
  exact mul_lt_mul_of_pos_left hu' (by norm_num)

#print axioms grows
#print axioms below_end
#print axioms escape
#print axioms bulk
#print axioms budget
#print axioms uniform_upper
end
end Periodic.PhaseCount
