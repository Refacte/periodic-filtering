import CriticalPolynomial
namespace Periodic.CriticalDenom
noncomputable section
open Finset Periodic.CriticalDegree Periodic.CriticalPolynomial
set_option maxHeartbeats 1000000
variable {i n m : ℕ}

def q (m : ℕ) : ℕ := 2^(2*m) * m.factorial * (m+1).factorial

theorem pos (m : ℕ) : 0 < q m := by unfold q; positivity

theorem nested (h : n ≤ m) : q n ∣ q m := by
  unfold q
  exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ (by omega))
    (Nat.factorial_dvd_factorial h)) (Nat.factorial_dvd_factorial (by omega))

theorem forcing (hn : 1 ≤ n) (hm : n ≤ m) : (n+1)*2^(n+1) ∣ q m := by
  rw [Nat.mul_comm]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : n+1 ≤ 2*m)) _)
    (Nat.dvd_factorial (by omega) (by omega))

/-- Each earlier denominator still leaves room for both the power-of-two
shift and the final division by the current row number. -/
theorem link (hi : i < n) (hm : n ≤ m) : q i * 2^(n+1-i) * n ∣ q m := by
  have h : i.factorial*n ∣ m.factorial := by
    apply dvd_trans _ (Nat.factorial_dvd_factorial hm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Nat.factorial_succ, Nat.mul_comm i.factorial]
    exact mul_dvd_mul_left _ (Nat.factorial_dvd_factorial (by omega))
  have hp : 2^(2*i)*2^(n+1-i) ∣ (2:ℕ)^(2*m) := by
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  have he := mul_dvd_mul (mul_dvd_mul hp h)
    (Nat.factorial_dvd_factorial (show i+1 ≤ m+1 by omega))
  unfold q
  convert he using 1
  ring

theorem integral_term (hi : i < n) (hc : ∃ z : ℤ, (z:ℝ) = q i * coeff i) :
    ∃ z : ℤ, (z:ℝ) = (q n:ℝ)*(2/n)*term coeff n i := by
  obtain ⟨z,hz⟩ := hc
  obtain ⟨w,hw⟩ := link hi le_rfl
  have hn : 0 < n := by omega
  refine ⟨2*z*w*(i.choose (n+1-i):ℤ),?_⟩
  unfold term
  rw [hw]
  push_cast
  rw [hz,one_div,inv_pow]
  field_simp

theorem integral_source (hn : 1 ≤ n) : ∃ z : ℤ, (z:ℝ) = (q n:ℝ)*(2/n)*source n := by
  obtain ⟨w,hw⟩ := forcing hn le_rfl
  have h : 0 < n := hn
  refine ⟨2*(-1:ℤ)^(n+1)*w,?_⟩
  unfold source
  rw [hw]
  push_cast
  field_simp

theorem integral (n : ℕ) : ∃ z : ℤ, (z:ℝ) = q n * coeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨0,by rw [(rows 0).zero]; simp⟩
    have hs : ∀ i : Fin n, ∃ z : ℤ,
        (z:ℝ) = (q n:ℝ)*(2/n)*term coeff n i.val :=
      fun i => integral_term i.isLt (ih i i.isLt)
    choose Z hZ using hs
    obtain ⟨w,hw⟩ := integral_source (show 1 ≤ n by omega)
    refine ⟨w-∑ i : Fin n, Z i,?_⟩
    rw [(rows n).step n (by omega) le_rfl,
      ← Fin.sum_univ_eq_sum_range (fun i => term coeff n i) n]
    push_cast
    rw [hw, ← mul_assoc, mul_sub, mul_sum]
    simp only [hZ]

#print axioms pos
#print axioms nested
#print axioms forcing
#print axioms link
#print axioms integral_term
#print axioms integral_source
#print axioms integral
end
end Periodic.CriticalDenom
