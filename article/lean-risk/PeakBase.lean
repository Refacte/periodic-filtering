import RateTransfer
namespace Periodic.PeakBase
noncomputable section
open RateTransfer
set_option maxHeartbeats 2400000

/-- The argument m is the number of later positive drops.
The final, zero drop is treated separately. -/
def gap (m : ℕ) : ℝ := 4^(m+2)-2

def b (m : ℕ) : ℝ := dy (-gap m)

def fac : ℕ → ℝ
  | 0 => 4.3
  | _+1 => 2.2

def cap : ℕ → ℝ
  | 0 => 2
  | _+1 => 1.001

theorem first : gap 0 = 14 ∧ b 0 = 1/16384 := by
  have e : gap 0 = 14 := by norm_num [gap]
  refine ⟨e,?_⟩
  rw [b,e]
  unfold dy
  rw [Real.rpow_neg (by norm_num)]
  norm_num

theorem step (m : ℕ) : gap (m+1) = 4*gap m + 6 := by
  unfold gap
  rw [show m+1+2=m+2+1 by omega,pow_succ]
  ring

theorem scale (m : ℕ) : b (m+1) = b m ^4/64 := by
  unfold b
  rw [step,pow,show -(4*gap m + 6) = ↑(4:ℕ)*(-gap m)+(-6) by push_cast;ring,add]
  have h : dy (-6) = 1/64 := by unfold dy; rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [h]
  ring

theorem small (m : ℕ) : 0 < b m ∧ b m ≤ 1/16384 ∧ 14 ≤ gap m := by
  have h : 14 ≤ gap m := by
    induction m with
    | zero => exact first.1.ge
    | succ m ih => rw [step];linarith
  exact ⟨pos _,(RateTransfer.mono (neg_le_neg (first.1.le.trans h))).trans first.2.le,h⟩

theorem ordered : Monotone gap := by
  apply monotone_nat_of_le_succ
  intro n
  rw [step]
  linarith only [(small n).2.2]

theorem price {m n : ℕ} (h : m+1 ≤ n) :
    dy (-(4^(n+2))) < b m ^4/128 := by
  have lo := ordered h
  rw [step] at lo
  have hv : dy (-7) = 1/128 := by unfold dy; rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [b,pow,div_eq_mul_one_div,← hv,← add]
  apply RateTransfer.strict
  push_cast
  change 4*gap m+6 ≤ (4:ℝ)^(n+2)-2 at lo
  linarith only [lo]

theorem terminal (n : ℕ) : dy (-(4^(n+2))) < 0.0003 - 4.3*b 0 := by
  have h : 16 ≤ (4:ℝ)^(n+2) := by
    have e := ordered (Nat.zero_le n)
    rw [first.1,gap] at e
    linarith only [e]
  have hf : dy (-16) = 1/65536 := by unfold dy;rw [Real.rpow_neg (by norm_num)];norm_num
  rw [first.2]
  exact lt_of_le_of_lt (RateTransfer.mono (neg_le_neg h)) (by rw [hf];norm_num)

#print axioms first
#print axioms step
#print axioms scale
#print axioms small
#print axioms ordered
#print axioms price
#print axioms terminal
end
end Periodic.PeakBase
