import QuarticCutoff
import Mathlib.Data.Nat.Choose.Basic
namespace Periodic.QuarticRadius
open QuarticCutoff QuarticMass QuarticRows Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {i j k : ℕ}

theorem factorial (hk : k ≤ 4) (hw : 65 ≤ i+2*j) :
    ((k.factorial:ℝ)*i.choose k)*d^(i+2*j-10) ≤
      (3/4:ℝ)^(i+2*j)*lowCost := by
  apply le_trans _ (low hw)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg d_pos.le _)
  have hh : k.factorial * i.choose k ≤ (i+2*j)^4 := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    apply (Nat.descFactorial_le_pow i k).trans
    exact (Nat.pow_le_pow_left (show i ≤ i+2*j by omega) k).trans
      (Nat.pow_le_pow_right (by omega : 0 < i+2*j) hk)
  exact_mod_cast hh

theorem compare {ι : Type} {s : Finset ι} {w e a : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hδ : 12*c < 1/10^12)
    (he : ∀ i ∈ s, a i ≤ w i*c)
    (hn : ∑ i ∈ s, |e i| * w i ≤ 12) :
    ∑ i ∈ s, |e i| * a i < 1/10^12 := by
  apply lt_of_le_of_lt _ hδ
  apply le_trans _ (mul_le_mul_of_nonneg_right hn hc)
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he i hi) (abs_nonneg _)

theorem tail {ι : Type} {s : Finset ι} {a e : ι → ℝ} {n : ι → ℕ}
    (hc : ∀ i ∈ s, a i ≤ (3/4:ℝ)^(n i)*highCost)
    (hn : ∑ i ∈ s, |e i| * (3/4:ℝ)^(n i) ≤ 12) :
    ∑ i ∈ s, |e i| * a i < 1/10^12 :=
  compare (by norm_num [highCost]) (show 12*highCost < _ by rw [highCost,← mul_assoc]; exact allowance_high) hc hn

theorem derivative {s : Finset ℕ} {e : ℕ → ℝ} (hk : k ≤ 4)
    (hw : ∀ i ∈ s, 65 ≤ i+2*j)
    (hn : ∑ i ∈ s, |e i| * (3/4:ℝ)^(i+2*j) ≤ 12) :
    ∑ i ∈ s, |e i| * (((k.factorial:ℝ)*i.choose k)*d^(i+2*j-10)) < 1/10^12 := by
  have hδ : 12*lowCost < 1/10^12 := by
    unfold lowCost q
    linarith only [allowance_low]
  exact compare (by unfold lowCost q; have := d_pos; positivity) hδ
    (fun i hi => factorial hk (hw i hi)) hn

#print axioms factorial
#print axioms compare
#print axioms tail
#print axioms derivative
end
end Periodic.QuarticRadius

