import PeakBridge
namespace Periodic.PeakSlow
noncomputable section
open Real PeakBridge
set_option maxHeartbeats 2000000

/-- k is the target number of lags, N the number of fast poles.
As d goes from zero to 2k, the physical knot goes from 2k to zero. -/
def slow (N k d : ℕ) : ℝ := (2:ℝ)^(-(↑(2*k-d:ℕ):ℝ)/(1024*N))

theorem lower {x : ℝ} (hl : -0.01 ≤ x) (hu : x ≤ 0) :
    0.99 ≤ (2:ℝ)^x ∧ (2:ℝ)^x ≤ 1 := by
  constructor
  · rw [rpow_def_of_pos (by norm_num)]
    have q := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    have p := mul_le_mul_of_nonpos_right q hu
    linarith only [p,hl,Real.add_one_le_exp (log 2*x)]
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hu

theorem bounds {k N : ℕ} (hk : 0 < k) (h : k ≤ 2*N) (d : ℕ) :
    0.99 ≤ slow N k d ∧ slow N k d ≤ 1 := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have a : (↑(2*k-d:ℕ):ℝ) ≤ 4*N := by exact_mod_cast (show 2*k-d ≤ 4*N by omega)
  exact lower ((le_div_iff₀ (by positivity)).mpr (by linarith only [a,hn]))
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))

def grid {k N : ℕ} (hk : 0 < k) (h : k ≤ 2*N) : PeakBridge.Grid N :=
  ⟨slow N k,fun d _ => (bounds hk h d).1,fun d _ => (bounds hk h d).2⟩

theorem moments {k N j : ℕ} (hk : 0 < k) (h : k ≤ 2*N) (hj : j ≤ 2*k) :
    mu (grid hk h) (2*k-j) =
    (2:ℝ)^(-(j:ℝ)/(1024*N)) + PoleSeries.spikes N (2*k-j) := by
  unfold mu
  change slow N k (2*k-j) + _ = _
  rw [slow,show 2*k-(2*k-j)=j by omega]

#print axioms lower
#print axioms bounds
#print axioms moments
end
end Periodic.PeakSlow
