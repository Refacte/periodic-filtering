import PoleSeries
namespace Periodic.PoleMixture
noncomputable section
open PoleSchedule PolePower PoleSeries Finset
set_option maxHeartbeats 2200000

/-- The slow component is allowed to vary within the uniform bounds. -/
theorem band (n d : ℕ) (hd : d ≤ 4*n+1) {B : ℝ} (hl : 0.99 ≤ B) (hu : B ≤ 1) :
    0.99*(2:ℝ)^F d ≤ B + spikes n d ∧
    B + spikes n d ≤ 1.01*(2:ℝ)^F d := by
  have nonneg (i : ℕ) (_ : i ∈ range n) : (0:ℝ) ≤ 2^power i d :=
    (zpow_pos (by norm_num) _).le
  have pos : (0:ℝ) ≤ (1/2)^n := by positivity
  rcases le_or_gt d 1 with h|h
  · obtain ⟨hf,hs⟩ := ends h
    have t := tail 0 n d (Nat.zero_le _) (fun i _ => hs i)
    rw [show spikes 0 d = 0 by simp [spikes]] at t
    have s : (0:ℝ) ≤ spikes n d := sum_nonneg nonneg
    rw [hf,zpow_zero]
    constructor <;> linarith only [hl,hu,s,t,pos]
  obtain ⟨i,hi,hf,lo,_,ht⟩ := designated h hd
  have hm : 4*i+2 ≤ d := by
    by_contra! hh
    have he := earlier hh
    omega
  have t := tail (i+1) n d hi (fun j hj => ht j hj)
  have y : (2:ℝ)^power i d ≤ spikes n d :=
    single_le_sum nonneg (mem_range.mpr hi)
  have hw := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) lo
  rw [hf] at hw ⊢
  norm_num at hw
  constructor <;> linarith only [head i d hm,hl,hu,t,y,pos,hw]

theorem ratio (n d : ℕ) (hd : d ≤ 4*n+1)
    {A B : ℝ} (al : 0.99 ≤ A) (au : A ≤ 1) (bl : 0.99 ≤ B) (bu : B ≤ 1) :
    let q := (2:ℝ)^(F (d-1) - F d)
    0.97*q ≤ (B+spikes n (d-1))/(A+spikes n d) ∧
    (B+spikes n (d-1))/(A+spikes n d) ≤ 1.03*q := by
  obtain ⟨hl,hu⟩ := band n d hd al au
  obtain ⟨ll,lu⟩ := band n (d-1) (by omega) bl bu
  have hp : (0:ℝ) < 2^F d := zpow_pos (by norm_num) _
  have hm : 0 < A+spikes n d := by linarith only [hp,hl]
  have hq : (0:ℝ) < 2^(F (d-1)-F d) := zpow_pos (by norm_num) _
  have ha := mul_le_mul_of_nonneg_left hu hq.le
  have hb := mul_le_mul_of_nonneg_left hl hq.le
  have he := mul_pos hq hp
  rw [show F (d-1)=F (d-1)-F d+F d by omega,
     zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)] at ll lu
  exact ⟨(le_div_iff₀ hm).mpr (by linarith only [ha,ll,he]),
    (div_le_iff₀ hm).mpr (by linarith only [hb,lu,he])⟩

#print axioms band
#print axioms ratio
end
end Periodic.PoleMixture
