import PhaseWaveLimits
import PhaseExtreme
namespace Periodic.PhasePeak
noncomputable section
open Real Filter Set Periodic.PhaseProfile Periodic.PhaseDisplacement
open Periodic.PhaseWaveLimits Periodic.PhaseModulation
open scoped Topology
set_option maxHeartbeats 1200000
variable {t c : ℝ}

def worst (c : ℝ) := limsup (fun T => |remainder T-c|) (𝓝[>] (0:ℝ))

theorem max_point (c : ℝ) : ∃ t ∈ Icc (1:ℝ) 2,
    ∀ u ∈ Icc (1:ℝ) 2, |wave u-c| ≤ |wave t-c| :=
  isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num))
    ((PhaseWaveLimits.continuous.sub continuousOn_const).abs)

theorem upper (h : ∀ u ∈ Icc (1:ℝ) 2, |wave u-c| ≤ t) :
    ∀ᶠ T in 𝓝[>] (0:ℝ), |remainder T-c| ≤ t+|PhaseDisplacement.residual T| := by
  filter_upwards [representation] with T hT
  obtain ⟨u,hu,he⟩ := hT
  have hh := h u hu
  rw [he] at hh
  calc
    _ = |(remainder T - PhaseDisplacement.residual T - c) + PhaseDisplacement.residual T| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_left hh _)

theorem lower (c : ℝ) (ht : t ∈ Icc (1:ℝ) 2) : |wave t-c| ≤ worst c := by
  obtain ⟨T,h,hc⟩ := realize ht
  have hl := ((hc.sub_const c).abs).limsup_eq
  obtain ⟨u,_,hu⟩ := max_point c
  have hh : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) (fun z => |remainder z-c|) := by
    refine ⟨|wave u-c|+1,?_⟩
    change ∀ᶠ z in 𝓝[>] (0:ℝ), |remainder z-c| ≤ |wave u-c|+1
    filter_upwards [upper hu,small.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)|<1))]
      with z hz he
    exact hz.trans (add_le_add_right he.le _)
  exact hl.ge.trans (h.limsup_comp_le_limsup
    (isCoboundedUnder_le_of_le _ (fun z => abs_nonneg (remainder z-c))) hh)

theorem sharp (c : ℝ) : ∃ t ∈ Icc (1:ℝ) 2, worst c = |wave t-c| := by
  obtain ⟨t,ht,h⟩ := max_point c
  have hh := (tendsto_const_nhds (x := |wave t-c|)).add small.abs
  rw [abs_zero,add_zero] at hh
  refine ⟨t,ht,le_antisymm ?_ (lower c ht)⟩
  exact (limsup_le_limsup (upper h)
    (isCoboundedUnder_le_of_le _ (fun z => abs_nonneg (remainder z-c)))
    hh.isBoundedUnder_le).trans hh.limsup_eq.le

#print axioms max_point
#print axioms upper
#print axioms lower
#print axioms sharp
end
end Periodic.PhasePeak
