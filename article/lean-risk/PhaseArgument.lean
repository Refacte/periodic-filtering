import CriticalRoot
namespace Periodic.PhaseArgument
noncomputable section
open Real Set Filter Periodic.CriticalRate Periodic.CriticalRoot
open scoped Topology
set_option maxHeartbeats 1200000
variable {t : ℝ}

theorem range (ht : t ∈ Icc (1:ℝ) 2) : 0 < r t ∧ r t ≤ 4 := by
  obtain ⟨a,b,_⟩ := spec ht.1 ht.2
  constructor <;> linarith

/-- Order continuity at the closed endpoints needs no inverse derivative. -/
theorem continuity : ContinuousOn r (Icc (1:ℝ) 2) := by
  intro t ht
  obtain ⟨h1,_,h2⟩ := spec ht.1 ht.2
  have hm := CriticalStrict.strict (v := 0) le_rfl (by norm_num)
  have hq : Tendsto (fun u : ℝ => u/4) (𝓝[Icc (1:ℝ) 2] t) (𝓝 (t/4)) :=
    (continuousWithinAt_id.div_const 4).tendsto
  apply tendsto_order.mpr
  constructor
  · intro z hz
    let p := max z (4/5)
    have hp : 4/5 ≤ p := le_max_right _ _
    have hh : g 0 p < t/4 := (hm hp h1.le (max_lt hz h1)).trans_eq h2
    filter_upwards [self_mem_nhdsWithin,hq.eventually (lt_mem_nhds hh)] with u hu hg
    obtain ⟨a,_,b⟩ := spec hu.1 hu.2
    change g 0 p < u/4 at hg
    by_contra! hn
    have hc := hm.monotoneOn a.le hp (hn.trans (le_max_left z (4/5)))
    linarith
  · intro z hz
    have hp : 4/5 ≤ z := le_of_lt (h1.trans hz)
    have hh : t/4 < g 0 z := h2.symm.trans_lt (hm h1.le hp hz)
    filter_upwards [self_mem_nhdsWithin,hq.eventually (gt_mem_nhds hh)] with u hu hg
    obtain ⟨a,_,b⟩ := spec hu.1 hu.2
    change u/4 < g 0 z at hg
    by_contra! hn
    have hc := hm.monotoneOn hp a.le hn
    linarith

#print axioms range
#print axioms continuity
end
end Periodic.PhaseArgument
