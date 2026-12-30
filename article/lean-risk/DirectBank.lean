import DirectEdge
import PoleOutput
namespace Periodic.DirectBank
noncomputable section
open Set Physical PoleLoss PeakBridge PoleOutput PeakRecord
set_option maxHeartbeats 3100000

def count (n : ℕ) := (n+2)/2
def slow (n : ℕ) : ℝ := 1/(1024*count n)
def exponent (n j : ℕ) : ℝ := -(j:ℝ)/(1024*count n)
def mixture (n j : ℕ) := total (slow n) (exponent n j) (count n) (2*(n+1)-j)

variable {n j m : ℕ}

theorem range (n : ℕ) : 0 ≤ slow n ∧ slow n ≤ 0.01 := by
  have h : (1:ℝ) ≤ count n := by exact_mod_cast (show 1 ≤ count n by unfold count; omega)
  unfold slow
  exact ⟨by positivity,(div_le_iff₀ (by linarith only [h])).mpr (by linarith only [h])⟩

theorem limits (hj : j ≤ 2*(n+1)) : -0.01 ≤ exponent n j ∧ exponent n j ≤ 0 := by
  have h : (1:ℝ) ≤ count n := by exact_mod_cast (show 1 ≤ count n by unfold count; omega)
  have h₁ : (j:ℝ) ≤ 4*count n := by exact_mod_cast (show j ≤ 4*count n by unfold count; omega)
  unfold exponent
  exact ⟨(le_div_iff₀ (by linarith only [h])).mpr (by linarith only [h,h₁]),
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)⟩

theorem moments (hj : j ≤ 2*(n+1)) :
    R (mixture n j) = mu (bank n) (2*(n+1)-j) := by
  unfold R mixture bank
  rw [physical (range n).1 (range n).2,PeakSlow.moments _ _ hj]
  rfl

theorem displaced (h : 2*(n+1)-j=2*m+2) {v : ℝ}
    (hv : 0 ≤ v) (hl : v ≤ 1/speed m) :
    mixture n j (-v) ≤ 9*speed m^2*R (mixture n j) := by
  have hj : j ≤ 2*(n+1) := by omega
  apply value (i:=m/2) (range n).1 (range n).2 (limits hj).1 (limits hj).2
    (by omega) hv
  exact (mul_comm _ v).trans_le ((le_div_iff₀ (scale m).1).mp hl)

theorem endBound {v : ℝ} (hv : v ≤ 0.018) :
    mixture n (2*(n+1)) (-v) ≤ 2.1 := by
  unfold mixture total PoleAmplitude.cell
  rw [Nat.sub_self]
  apply PoleDensity.finalCell _ (by linarith only [hv]) (fun j _ => fast j 0 v)
  have h : (1:ℝ) ≤ count n := by exact_mod_cast (show 1 ≤ count n by unfold count; omega)
  have g : exponent n (2*(n+1))-slow n*(-v) ≤ 0 := by
    unfold exponent slow
    have hg : (2:ℝ) ≤ ((2*(n+1):ℕ):ℝ) := by exact_mod_cast (show 2 ≤ 2*(n+1) by omega)
    rw [div_mul_eq_mul_div,← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hg,hv]) (by positivity)
  have r := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1:ℝ) ≤ 2) g
  have z := (PoleAmplitude.base (range n).1 (range n).2).1
  exact (div_le_div_of_nonneg_right r (by linarith only [z])).trans
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by norm_num) z.le)

#print axioms range
#print axioms limits
#print axioms moments
#print axioms displaced
#print axioms endBound
end
end Periodic.DirectBank
