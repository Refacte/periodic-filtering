import CriticalPolynomial
namespace Periodic.CriticalHorner
noncomputable section
open Finset Periodic.CriticalTriangle
set_option maxHeartbeats 1000000
variable {p : ℕ → ℝ} {c : ℕ → ℤ} {m P : ℕ} {q : ℤ}

/-- Descending signed Horner scan with the position-dependent left shift. -/
def scan (c : ℕ → ℤ) (x : ℤ) (P m : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => scan c x P m i*x + c (m-i)*2^(i*P)

theorem expand (c : ℕ → ℤ) (x : ℤ) (P m j : ℕ) :
    scan c x P m j = ∑ i ∈ range j, c (m-i)*2^(i*P)*x^(j-1-i) := by
  induction j with
  | zero => simp [scan]
  | succ j ih =>
    rw [scan,ih,sum_mul,sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [mul_assoc _ (x^(j-1-i)), ← pow_succ, show j-1-i+1 = j-i by omega]

theorem reverse (c : ℕ → ℤ) (x : ℤ) (P m : ℕ) :
    scan c x P m (m+1) = ∑ i ∈ range (m+1), c i*2^((m-i)*P)*x^i := by
  rw [expand, ← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  simp only [Nat.add_sub_cancel, show m-(m-i) = i by omega]

theorem scaled (hc : ∀ i ≤ m, (c i:ℝ) = q*p i) (x : ℤ) (P : ℕ) :
    (scan c x P m (m+1):ℝ) = q*2^(m*P)*poly p m ((x:ℝ)/2^P) := by
  rw [reverse,poly]
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  have he : (2:ℝ)^(m*P) = 2^((m-i)*P)*(2^P)^i := by
    rw [← pow_mul, ← pow_add, Nat.mul_comm P i, ← Nat.add_mul, Nat.sub_add_cancel h]
  rw [hc i h,he,div_pow]
  field_simp

theorem value (hq : 0 < q) (hc : ∀ i ≤ m, (c i:ℝ) = q*p i) (x y : ℤ) (P : ℕ) :
    ((scan c y P m (m+1) - scan c x P m (m+1) : ℤ) : ℝ) / (q*2^(m*P)) =
      poly p m ((y:ℝ)/2^P) - poly p m ((x:ℝ)/2^P) := by
  push_cast
  rw [scaled hc,scaled hc,← mul_sub]
  field_simp

#print axioms expand
#print axioms reverse
#print axioms scaled
#print axioms value
end
end Periodic.CriticalHorner
