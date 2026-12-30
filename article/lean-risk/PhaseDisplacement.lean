import PhaseTarget
import PhaseProfile
import MatchedJoined
namespace Periodic.PhaseDisplacement
noncomputable section
open Real Filter Set Periodic.PhaseTarget Periodic.PhaseProfile
open scoped Topology
set_option maxHeartbeats 1200000
variable {T t : ℝ}

def offset (T : ℝ) := 2*π/√(W T) - J T

def residual (T : ℝ) := offset T - Φ (mant T)

theorem normalized (h : 0 < T) (hu : T < 2) : mant T ∈ Icc (1:ℝ) 2 :=
  ⟨PhaseTarget.lower h,(PhaseTarget.upper h hu).le⟩

theorem bound (h : 0 < T) (hu : T < 2) (hj : 20 ≤ J T) :
    |residual T| ≤ 21/(J T:ℝ) := by
  obtain ⟨hp,he⟩ := inverse h.le
  have hm := normalized h hu
  have hq := MatchedJoined.uniform hp hm.1 hm.2 hj (he.trans (reconstruct T).symm)
  have h20 : (20:ℝ) ≤ J T := by exact_mod_cast hj
  have hj' : (0:ℝ) < J T := by linarith
  have he' : 349/(J T:ℝ)^2 + π^2/(3*J T) ≤ 21/(J T:ℝ) := by
    have hπ : π^2 ≤ 10 := by nlinarith [pi_lt_d2,pi_pos]
    field_simp
    linarith [mul_le_mul_of_nonneg_right hπ hj'.le]
  unfold residual offset Φ
  obtain ⟨a,b⟩ := abs_lt.mp hq
  exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ π^2/(3*J T) by positivity]⟩

theorem small : Tendsto residual (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp large).const_div_atTop (21:ℝ)
  have h' := h.neg
  rw [neg_zero] at h'
  have he : ∀ᶠ T in 𝓝[>] (0:ℝ), |residual T| ≤ 21/(J T:ℝ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<2)),large.eventually (eventually_ge_atTop 20)]
      with T hp hu hj
    exact bound hp hu hj
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h' h
    (he.mono fun _ hh => (abs_le.mp hh).1) (he.mono fun _ hh => (abs_le.mp hh).2)

theorem bracket : ∀ᶠ T in 𝓝[>] (0:ℝ),
    Φ 2 + residual T ≤ offset T ∧ offset T ≤ Φ 1 + residual T := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<2))] with T hp hu
  have hm := normalized hp hu
  have lo := decrease.antitoneOn hm (right_mem_Icc.mpr (by norm_num)) hm.2
  have hi := decrease.antitoneOn (left_mem_Icc.mpr (by norm_num)) hm hm.1
  unfold residual
  constructor <;> linarith

theorem bounded : ∀ᶠ T in 𝓝[>] (0:ℝ), 0 ≤ offset T ∧ offset T ≤ 3 := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ)<2)),large.eventually (eventually_ge_atTop 9)]
    with T hp hu hj
  have hm := normalized hp hu
  obtain ⟨a,b⟩ := inverse (show 0 < T from hp).le
  obtain ⟨l,u⟩ := MatchedThirtyThree.equation_one a hm.1 hm.2 hj (b.trans (reconstruct T).symm)
  unfold offset
  constructor <;> linarith

#print axioms normalized
#print axioms bound
#print axioms small
#print axioms bracket
#print axioms bounded
end
end Periodic.PhaseDisplacement
