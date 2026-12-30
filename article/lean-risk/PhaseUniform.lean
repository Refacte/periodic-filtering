import PhaseDefect
namespace Periodic.PhaseUniform
open Finset Real PhaseAngle PhaseGame PhaseCount PhaseTail PhaseDefect
noncomputable section
set_option maxHeartbeats 2000000
variable {p q s r : ℝ} {n k i m : ℕ} {u : ℕ → ℝ}

def travel (u : ℕ → ℝ) (p q s : ℝ) (m : ℕ) :=
  ∑ i ∈ range m, angle p q s (u i) (u (i+1))

theorem prefix_error (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : p ≤ q) (hr : 0 < r)
    (he : u m ≤ 4*p) (hm : m ≤ n+1) :
    |travel u p q s m / (s/(2*p*q)) - (m:ℝ)| ≤ m*(1/r)+(r+4)*5 := by
  have z : ∑ i ∈ range m, (u (i+1)-u i)/(2*p*q) ≤ 5 := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_range_sub,hc.1]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < 2*p*q)]
    nlinarith only [he,mul_le_mul_of_nonneg_left (show 1 ≤ 2*q by linarith) hp.le]
  have h : ∑ i ∈ range m, (angle p q s (u i) (u (i+1))/(s/(2*p*q))-1) =
        travel u p q s m / (s/(2*p*q)) - (m:ℝ) := by
    simp only [travel,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
      div_eq_mul_inv, ← sum_mul]
  rw [← h]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have g := sum_le_sum (s := range m) (fun i hi =>
    cell hp hq hpq hs hc hr ((mem_range.mp hi).trans_le hm))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at g
  exact g.trans (add_le_add_right (mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ r+4)) _)

theorem travel_eq (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hm : m ≤ n+1) :
    travel u p q s m = arctan (u m/s)-arctan (u 0/s) := by
  have hd : 0 < p*q/2 := by positivity
  calc
    _ = ∑ i ∈ range m, (arctan (u (i+1)/s)-arctan (u i/s)) := by
      apply sum_congr rfl
      intro i hi
      have hj := (mem_range.mp hi).trans_le hm
      exact (single hp hq hpq hs (hd.trans_le (hc.2.2.2 i hj).1) (hc.2.2.1 i hj)).1
    _ = _ := sum_range_sub (fun i => arctan (u i/s)) m

theorem end_defect (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hm : m ≤ n+1)
    (hu : s ≤ p → p ≤ u m) :
    0 ≤ π-travel u p q s m ∧ π-travel u p q s m ≤ 4*s/(p*q) := by
  have hd : 0 < p*q/2 := by positivity
  have h0 : 0 ≤ travel u p q s m := by
    apply sum_nonneg
    intro i hi
    exact (arctan_pos.mpr (div_pos hs
      (hd.trans_le (hc.2.2.2 i ((mem_range.mp hi).trans_le hm)).1))).le
  rw [travel_eq hp hq hpq hs hc hm, hc.1,neg_div,arctan_neg,endpoint hp hs] at h0 ⊢
  constructor
  · linarith only [arctan_lt_pi_div_two (u m/s),arctan_pos.mpr (div_pos hs hp)]
  have hl : s/p ≤ s/(p*q) :=
    div_le_div_of_nonneg_left hs.le (by positivity)
      (by nlinarith [show q ≤ 1 by linarith])
  rw [mul_div_assoc]
  rcases le_or_gt s p with h|h
  · have h' := arctan_mono (div_le_div_of_nonneg_right (hu h) hs.le)
    rw [endpoint hp hs] at h'
    linarith only [h',hl,PhaseFair.atan_strict (div_pos hs hp),div_pos hs hp]
  · have hv := PhaseFair.atan_strict (show (0:ℝ) < 1 by norm_num)
    rw [arctan_one] at hv
    linarith only [h0,hv,hl,(one_lt_div hp).mpr h]

theorem discarded (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hm : m+2 ≤ n+1)
    (hu : s ≤ p → p ≤ u (m+2)) :
    |π/(s/(2*p*q))-travel u p q s m / (s/(2*p*q))| ≤ 16 := by
  obtain ⟨hl,hr⟩ := end_defect hp hq hpq hs hc hm hu
  have h : ∀ i < n+1, 0 ≤ angle p q s (u i) (u (i+1)) ∧
      angle p q s (u i) (u (i+1)) ≤ 2*s/(p*q) := by
    intro i hi
    have hd : 0 < p*q/2 := by positivity
    have d := hd.trans_le (hc.2.2.2 i hi).1
    refine ⟨(arctan_pos.mpr (div_pos hs d)).le,?_⟩
    rw [show 2*s/(p*q)=s/(p*q/2) by ring]
    exact (PhaseFair.atan_strict (div_pos hs d)).le.trans
      (div_le_div_of_nonneg_left hs.le hd (hc.2.2.2 i hi).1)
  have ht : travel u p q s (m+2) = travel u p q s m +
      angle p q s (u m) (u (m+1)) + angle p q s (u (m+1)) (u (m+2)) := by
    unfold travel
    rw [sum_range_succ,sum_range_succ]
  rw [ht] at hl hr
  have g := h m (by omega)
  have j := h (m+1) hm
  rw [← sub_div,abs_of_nonneg (div_nonneg (by linarith only [g.1,j.1,hl]) (by positivity)),
      div_le_iff₀ (by positivity : 0 < s/(2*p*q))]
  rw [show 16*(s/(2*p*q))=4*s/(p*q)+2*s/(p*q)+2*s/(p*q) by ring]
  linarith only [g.2,j.2,hr]


/-- Uniform leading term at effective length m, including arbitrarily small fixed
or varying biases. Here the length in the paper is n+2=m+3+k. -/
theorem length_error (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : p ≤ q)
    (hl : (4:ℝ)^(2^k : ℕ) ≤ 1/p)
    (hu : 1/p ≤ (4:ℝ)^(2^(k+1) : ℕ)) (hb : m+2+k = n+1) (hm : 0 < m) :
    |π/(s/(2*p*q))-(m:ℝ)| ≤ 6*√(m:ℝ)+36 := by
  have ht : q < 2*p*(2:ℝ)^(2^(k+2) : ℕ) := by
    rw [pow_succ (2:ℕ) (k+1), Nat.mul_comm, pow_mul, show (2:ℝ)^2=4 by norm_num]
    have h := (div_le_iff₀ hp).mp hu
    linarith only [hp,hpq,h]
  have he : u m ≤ 4*p := by
    by_contra! z
    have hr : m+(k+2) ≤ n+1 := by omega
    exact ht.not_ge ((escape hp hq hc hr z.le).trans (below_end hp hq hs hc hr))
  have hz := discarded hp hq hpq hs hc (m := m) (by omega)
    (fun h => large hp hq hpq hs hc h hl hb)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hr := Real.sqrt_pos.mpr hmp
  have g := prefix_error hp hq hpq hs hc hsmall hr he (by omega)
  have e : (m:ℝ)*(1/√(m:ℝ))=√(m:ℝ) := by
    rw [← mul_div_assoc,mul_one,div_eq_iff hr.ne',← pow_two,Real.sq_sqrt hmp.le]
  rw [e] at g
  apply le_trans (abs_sub_le _ (travel u p q s m / (s/(2*p*q))) _)
  linarith only [g,hz]

#print axioms prefix_error
#print axioms travel_eq
#print axioms end_defect
#print axioms discarded
#print axioms length_error
end
end Periodic.PhaseUniform
