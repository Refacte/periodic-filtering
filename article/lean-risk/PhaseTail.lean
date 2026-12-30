import PhaseCount
import PhaseFair
namespace Periodic.PhaseTail
open Finset Real PhaseAngle PhaseGame PhaseCount
noncomputable section
set_option maxHeartbeats 1700000
variable {p q s : ℝ} {n k i m : ℕ} {u : ℕ → ℝ}

theorem above_start (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (hc : chain n p q s u)
    (hi : i ≤ n+1) : -p ≤ u i := by
  induction i with
  | zero => exact hc.1.ge
  | succ i ih => exact (ih (Nat.le_of_succ_le hi)).trans (grows hp hq hs hc hi).le

/-- B = b/p satisfies 2+B' ≤ (2+B)^2 when s ≤ p. -/
theorem one (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : s ≤ p) (hi : i < n+1) :
    2+(p+u (i+1))/p ≤ (2+(p+u i)/p)^2 := by
  have ha : 0 ≤ p+u i := by linarith only [above_start hp hq hs hc hi.le]
  have hb : 0 ≤ p+u (i+1) := by linarith only [above_start hp hq hs hc hi]
  have ht : p+u (i+1) ≤ 1 := by linarith only [below_end hp hq hs hc hi,hpq]
  have h : p*(p+u (i+1))*(2-(p+u (i+1))) = q*(p+u i)^2+p^2+s^2 := by
    linear_combination hc.2.2.1 i hi - (2*p*u (i+1)+p^2)*hpq
  have h' : p*(p+u (i+1)) ≤ (p+u i)^2+2*p^2 := by
    nlinarith only [h, mul_nonneg (mul_nonneg hp.le hb) (sub_nonneg.mpr ht),
      pow_le_pow_left₀ hs.le hsmall 2,
      mul_le_mul_of_nonneg_right (show q ≤ 1 by linarith) (sq_nonneg (p+u i))]
  field_simp
  nlinarith only [h',mul_nonneg hp.le ha]

theorem iterate (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : s ≤ p) (hi : i+k ≤ n+1) :
    2+(p+u (i+k))/p ≤ (2+(p+u i)/p)^(2^k : ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : i+k < n+1 := hi
    have ha : 0 ≤ p+u (i+k) := by linarith only [above_start hp hq hs hc hk.le]
    rw [pow_succ (2:ℕ) k, pow_mul]
    exact (one hp hq hpq hs hc hsmall hk).trans
      (pow_le_pow_left₀ (by positivity) (ih hk.le) 2)

theorem large (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : s ≤ p)
    (hcold : (4:ℝ)^(2^k : ℕ) ≤ 1/p) (hb : m+k = n+1) : p ≤ u m := by
  have h := iterate hp hq hpq hs hc hsmall hb.le
  rw [hb,hc.2.1,hpq] at h
  have h4 : 4 < 2+(p+u m)/p := by
    by_contra! hn
    have hx : 0 ≤ p+u m := by
      linarith only [above_start hp hq hs hc (show m ≤ n+1 by omega)]
    linarith only [h,hcold,pow_le_pow_left₀ (by positivity) hn (2^k : ℕ)]
  have hx : 2 < (p+u m)/p := by linarith
  linarith only [(lt_div_iff₀ hp).mp hx]


theorem partial_phase (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hu : p ≤ u m) (hm : m ≤ n+1) :
    π/(2*(m:ℝ)+2) < s/(p*q) := by
  have hd : 0 < p*q/2 := by positivity
  have d i (hi : i < n+1) := hd.trans_le (hc.2.2.2 i hi).1
  have hu' : π/2-arctan (s/p) ≤ arctan (u m/s) := by
    rw [← endpoint hp hs]
    exact arctan_mono (div_le_div_of_nonneg_right hu hs.le)
  have ht : arctan (u m/s)-arctan (u 0/s) ≤ (m:ℝ)*(s/(p*q/2)) := by
    calc
      _ = ∑ i ∈ range m, (arctan (u (i+1)/s)-arctan (u i/s)) :=
        (sum_range_sub (fun i => arctan (u i/s)) m).symm
      _ ≤ ∑ _i ∈ range m, s/(p*q/2) := by
        apply sum_le_sum
        intro i hi
        have hj := (mem_range.mp hi).trans_le hm
        rw [← (single hp hq hpq hs (d i hj) (hc.2.2.1 i hj)).1]
        exact (PhaseFair.atan_strict (div_pos hs (d i hj))).le.trans
          (div_le_div_of_nonneg_left hs.le hd (hc.2.2.2 i hj).1)
      _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
  rw [hc.1,neg_div,arctan_neg,endpoint hp hs] at ht
  have hl : s/p ≤ s/(p*q) :=
    div_le_div_of_nonneg_left hs.le (by positivity)
      (by nlinarith [show q ≤ 1 by linarith])
  rw [div_lt_iff₀ (by positivity : 0 < 2*(m:ℝ)+2)]
  rw [show s/(p*q/2)=2*(s/(p*q)) by ring] at ht
  linarith only [ht,hl,hu', PhaseFair.atan_strict (div_pos hs hp)]

/-- For effective length m = n+1−k the gap scales at least like (pq/m)^2.
This conclusion remains valid at arbitrarily small p. -/
theorem uniform_lower (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u)
    (hcold : (4:ℝ)^(2^k : ℕ) ≤ 1/p) (hb : m+k = n+1) (hm : 0 < m) :
    π/(2*(m:ℝ)+2) < s/(p*q) := by
  rcases le_or_gt s p with h|h
  · exact partial_phase hp hq hpq hs hc (large hp hq hpq hs hc h hcold hb) (by omega)
  · have hv := PhaseFair.atan_strict (show (0:ℝ) < 1 by norm_num)
    rw [arctan_one] at hv
    have ht : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
    apply lt_trans (b := (1:ℝ))
    · rw [div_lt_iff₀ (by positivity : 0 < 2*(m:ℝ)+2)]
      linarith only [ht,hv]
    · rw [lt_div_iff₀ (by positivity : 0 < p*q)]
      nlinarith [show q ≤ 1 by linarith]

/-- With k chosen by consecutive powers of two in the logarithm of 1/p,
the lower and upper bounds differ by only two retained edges. -/
theorem sandwich (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : p ≤ q)
    (hl : (4:ℝ)^(2^k : ℕ) ≤ 1/p)
    (hu : 1/p ≤ (4:ℝ)^(2^(k+1) : ℕ)) (hb : m+2+k = n+1) (hm : 2 < m) :
    π/(2*((m:ℝ)+2)+2) < s/(p*q) ∧ s/(p*q) < 6*tan (π/m) := by
  have ht : q < 2*p*(2:ℝ)^(2^(k+2) : ℕ) := by
    rw [pow_succ (2:ℕ) (k+1), Nat.mul_comm, pow_mul, show (2:ℝ)^2=4 by norm_num]
    have h := (div_le_iff₀ hp).mp hu
    linarith only [hp,hpq,h]
  refine ⟨?_, uniform_upper hp hq hpq hs hc hsmall ht (by omega) hm⟩
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    uniform_lower hp hq hpq hs hc hl hb (by omega)

#print axioms above_start
#print axioms one
#print axioms iterate
#print axioms large
#print axioms partial_phase
#print axioms uniform_lower
#print axioms sandwich
end
end Periodic.PhaseTail
