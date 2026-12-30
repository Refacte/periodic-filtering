import PhaseOrder
import PhaseArgument
namespace Periodic.PhaseProfile
noncomputable section
open Real Filter Set Periodic.CriticalChains Periodic.CriticalLog Periodic.CriticalRoot
open scoped Topology
set_option maxHeartbeats 1200000
variable {x y t u : ℝ}

def Φ (t : ℝ) := phase (r t)

theorem energy (hx : 0 < x) (h : x ≤ y) : E x ≤ E y := by
  apply MatchedGrowth.rising h
  intro z hz
  have hp := hx.trans_le hz.1
  exact ⟨_,MatchedCell.critical_deriv (by linarith),by positivity⟩

theorem upper (hx : 0 < x) (h : x ≤ y) :
    phase x-phase y ≤ D x-D y := by
  have he := (right_sum hx).tsum_le_tsum (fun i =>
    energy (reverse_step hx i).2.1 (PhaseOrder.reverse h (i+1))) (right_sum (hx.trans_le h))
  unfold phase
  linarith only [he]

theorem distance_left (hx : 0 < x) (h : x ≤ y) (hu : y ≤ 4) :
    dist (phase x) (phase y) ≤ dist (D x) (D y) := by
  have hp : 0 ≤ phase x-phase y :=
    (sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hx h)).trans
      (PhaseOrder.lower hx h hu)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg hp]
  exact (upper hx h).trans (le_abs_self _)

theorem distance (ht : t ∈ Icc (1:ℝ) 2) (hu : u ∈ Icc (1:ℝ) 2) :
    dist (Φ t) (Φ u) ≤ dist (D (r t)) (D (r u)) := by
  obtain ⟨a,b⟩ := PhaseArgument.range ht
  obtain ⟨c,d⟩ := PhaseArgument.range hu
  rcases le_total (r t) (r u) with h|h
  · exact distance_left a h d
  · rw [dist_comm,dist_comm (D _)]
    exact distance_left c h b

theorem continuity : ContinuousOn Φ (Icc (1:ℝ) 2) := by
  intro t ht
  have hp := (PhaseArgument.range ht).1
  have hd : ContinuousAt D (r t) :=
    (continuousAt_const.div continuousAt_id hp.ne').sub
      (continuousAt_id.abs.log (abs_pos.mpr hp.ne').ne')
  have hc := hd.comp_continuousWithinAt (PhaseArgument.continuity t ht)
  rw [Metric.continuousWithinAt_iff] at hc ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hc ε hε
  exact ⟨δ,hδ,fun u hu h' => (distance hu ht).trans_lt (h hu h')⟩

theorem decrease : StrictAntiOn Φ (Icc (1:ℝ) 2) := by
  intro t ht u hu h
  have hp := (PhaseArgument.range ht).1
  have hq := (PhaseArgument.range hu).2
  have hh := CriticalRoot.order ht hu h
  apply sub_pos.mp
  exact (sub_pos.mpr (div_lt_div_of_pos_left (by norm_num) hp hh)).trans_le
    (PhaseOrder.lower hp hh.le hq)

#print axioms energy
#print axioms upper
#print axioms distance_left
#print axioms distance
#print axioms continuity
#print axioms decrease
end
end Periodic.PhaseProfile
