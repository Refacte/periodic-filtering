import PolePower
namespace Periodic.PoleSeries
noncomputable section
open PoleSchedule PolePower Finset
set_option maxHeartbeats 2500000

def spikes (n d : ℕ) : ℝ := ∑ i ∈ range n, (2:ℝ)^power i d

theorem rates (i : ℕ) : 62+2*i ≤ rate i := by
  induction i with
  | zero => norm_num [rate]
  | succ i ih => rw [rate]; omega

theorem split {i d : ℕ} (h : 4*(i+1)+2 ≤ d) :
    16384*(2:ℝ)^power i d ≤ (2:ℝ)^power (i+1) d := by
  have hs := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (separation h)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)] at hs
  norm_num at hs
  linarith only [hs]

theorem head (i d : ℕ) (h : 4*i+2 ≤ d) :
    spikes (i+1) d ≤ 1.001*(2:ℝ)^power i d := by
  induction i with
  | zero =>
    rw [spikes,sum_range_succ,sum_range_zero]
    linarith only [show (0:ℝ) ≤ 2^power 0 d from (zpow_pos (by norm_num) _).le]
  | succ i ih =>
    have a := ih (by omega)
    rw [show spikes (i+1+1) d = spikes (i+1) d + 2^power (i+1) d by
      unfold spikes; rw [sum_range_succ _ (i+1)]]
    linarith only [a,split h,show (0:ℝ) ≤ 2^power i d from (zpow_pos (by norm_num) _).le]

theorem small {i d : ℕ} (h : 2*power i d ≤ -(rate i:ℤ)) :
    (2:ℝ)^power i d ≤ 0.0005*(1/2:ℝ)^i := by
  have hw := rates i
  have hp : power i d ≤ -((11:ℤ)+i) := by omega
  have hl := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
  rw [zpow_neg,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),mul_inv,zpow_natCast,← inv_pow] at hl
  norm_num at hl
  rw [one_div]
  linarith only [hl,show (0:ℝ) ≤ (2⁻¹)^i by positivity]

theorem tail (m n d : ℕ) (hm : m ≤ n)
    (h : ∀ i ≥ m, 2*power i d ≤ -(rate i:ℤ)) :
    spikes n d ≤ spikes m d + 0.001*(1-(1/2:ℝ)^n) := by
  induction n,hm using Nat.le_induction with
  | base => linarith only [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=m)]
  | succ n hn ih =>
    rw [show spikes (n+1) d = spikes n d + 2^power n d by
      unfold spikes; rw [sum_range_succ _ n],pow_succ]
    linarith only [ih,small (h n hn)]

#print axioms rates
#print axioms split
#print axioms head
#print axioms small
#print axioms tail
end
end Periodic.PoleSeries
