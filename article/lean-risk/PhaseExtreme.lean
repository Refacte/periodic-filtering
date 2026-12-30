import PhaseDisplacement
import Mathlib.Topology.Order.LiminfLimsup
namespace Periodic.PhaseExtreme
noncomputable section
open Real Filter Set Periodic.PhaseTarget Periodic.PhaseProfile Periodic.PhaseDisplacement
open scoped Topology
set_option maxHeartbeats 1200000

theorem below : IsBoundedUnder (· ≥ ·) (𝓝[>] (0:ℝ)) offset :=
  ⟨0,bounded.mono fun _ h => h.1⟩

theorem above : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) offset :=
  ⟨3,bounded.mono fun _ h => h.2⟩

theorem envelope : Φ 2 ≤ liminf offset (𝓝[>] (0:ℝ)) ∧
    limsup offset (𝓝[>] (0:ℝ)) ≤ Φ 1 := by
  have hl := (tendsto_const_nhds (x := Φ 2)).add small
  have hu := (tendsto_const_nhds (x := Φ 1)).add small
  rw [add_zero] at hl hu
  constructor
  · exact hl.liminf_eq.ge.trans (liminf_le_liminf
      (bracket.mono fun _ h => h.1) hl.isBoundedUnder_ge above.isCoboundedUnder_ge)
  · exact (limsup_le_limsup (bracket.mono fun _ h => h.2)
      below.isCoboundedUnder_le hu.isBoundedUnder_le).trans hu.limsup_eq.le

theorem subsequence {x : ℝ} {T : ℕ → ℝ}
    (h : Tendsto T atTop (𝓝[>] (0:ℝ))) (hc : Tendsto (offset ∘ T) atTop (𝓝 x)) :
    liminf offset (𝓝[>] (0:ℝ)) ≤ x ∧ x ≤ limsup offset (𝓝[>] (0:ℝ)) := by
  have hu := (IsBoundedUnder.mono h above).isCoboundedUnder_ge
  have hl := (IsBoundedUnder.mono h below).isCoboundedUnder_le
  exact ⟨(h.liminf_le_liminf_comp hu below).trans hc.liminf_eq.le,
    hc.limsup_eq.ge.trans (h.limsup_comp_le_limsup hl above)⟩

#print axioms below
#print axioms above
#print axioms envelope
#print axioms subsequence
end
end Periodic.PhaseExtreme
