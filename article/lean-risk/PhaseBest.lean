import PhasePeak
namespace Periodic.PhaseBest
noncomputable section
open Real Filter Set Periodic.PhaseProfile Periodic.PhasePeak
open Periodic.PhaseModulation
open scoped Topology
set_option maxHeartbeats 1200000

theorem range :
    ∃ lo ∈ Icc (1:ℝ) 2, ∃ hi ∈ Icc (1:ℝ) 2,
      ∀ t ∈ Icc (1:ℝ) 2, wave lo ≤ wave t ∧ wave t ≤ wave hi := by
  have hn : (Icc (1:ℝ) 2).Nonempty := nonempty_Icc.mpr (by norm_num)
  obtain ⟨lo,hl,h1⟩ := isCompact_Icc.exists_isMinOn hn PhaseWaveLimits.continuous
  obtain ⟨hi,hu,h2⟩ := isCompact_Icc.exists_isMaxOn hn PhaseWaveLimits.continuous
  exact ⟨lo,hl,hi,hu,fun _ ht => ⟨h1 ht,h2 ht⟩⟩

theorem formula {lo hi : ℝ} (hl : lo ∈ Icc (1:ℝ) 2) (hu : hi ∈ Icc (1:ℝ) 2)
    (h : ∀ t ∈ Icc (1:ℝ) 2, wave lo ≤ wave t ∧ wave t ≤ wave hi) (c : ℝ) :
    worst c = (wave hi-wave lo)/2 + |c-(wave hi+wave lo)/2| := by
  have a := (abs_le.mp (lower c hl)).1
  have b := (abs_le.mp (lower c hu)).2
  obtain ⟨t,ht,he⟩ := sharp c
  obtain ⟨p,q⟩ := h t ht
  apply le_antisymm
  · rw [he]
    exact abs_le.mpr ⟨by linarith [le_abs_self (c-(wave hi+wave lo)/2)],
      by linarith [neg_le_abs (c-(wave hi+wave lo)/2)]⟩
  · rw [add_comm,← le_sub_iff_add_le]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem optimizer : ∃ c₀ : ℝ, ∀ c : ℝ, worst c = worst c₀ + |c-c₀| := by
  obtain ⟨lo,hl,hi,hu,h⟩ := range
  refine ⟨(wave hi+wave lo)/2,fun c => ?_⟩
  rw [formula hl hu h c,formula hl hu h,sub_self,abs_zero,add_zero]

theorem unique : ∃! c₀ : ℝ, ∀ c : ℝ, worst c₀ ≤ worst c := by
  obtain ⟨c₀,h⟩ := optimizer
  refine ⟨c₀,(fun c => by linarith [h c,abs_nonneg (c-c₀)]),?_⟩
  intro x hx
  exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith [hx c₀,h x,abs_nonneg (x-c₀)]))

#print axioms range
#print axioms formula
#print axioms optimizer
#print axioms unique
end
end Periodic.PhaseBest
