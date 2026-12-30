import UniPrice
import Tradeoff

namespace Periodic.UniDecision
noncomputable section
open Set Grid KernelLimit UniPrice Filter
open scoped Topology
set_option maxHeartbeats 1700000

variable {p : ℝ → ℝ} {D A L : ℝ}

theorem threshold (h : Regular p) (hD : 0 ≤ D) :
    (∀ d, D ≤ d → Objective.optimum p Infimum.full d - Objective.optimum p Infimum.full D ≤
      (d-D)*L) ↔ charge h D ≤ L := by
  constructor
  · intro hv
    apply le_of_tendsto ((continuous_charge h hD).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi D)))
    filter_upwards [self_mem_nhdsWithin] with d hd
    have h' : D < d := hd
    refine (secant h hD h').1.trans ((div_le_iff₀ (sub_pos.mpr h')).mpr ?_)
    rw [mul_comm L]
    exact hv d h'.le
  · intro ht d hd
    have hv := support h hD (hD.trans hd)
    exact (show Objective.optimum p Infimum.full d - Objective.optimum p Infimum.full D ≤
      (d-D)*charge h D by linarith).trans (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hd))

theorem sign (h : Regular p) (D : ℝ) :
    charge h D = 0 ↔ ∀ j, 0 ≤ taps h D j := by
  constructor
  · intro he j
    have hc : Summable (taps h D) := Link.taps (full h D).1 h.hats
    have hn : Risk.loss (taps h D j) ≤ charge h D :=
      (Risk.summable_loss hc).le_tsum j (fun _ _ => (Risk.loss_bounds _).1)
    have hv : -taps h D j ≤ Risk.loss (taps h D j) := le_max_left _ _
    linarith
  · intro hn
    unfold charge Risk.penalty
    have e : (fun i => Risk.loss (taps h D i)) = fun _ => 0 :=
      funext fun i => max_eq_right (neg_nonpos.mpr (hn i))
    rw [e,tsum_zero]

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

theorem budget (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hA : 0 ≤ A) (hL : 0 ≤ L) :
    Tradeoff.price (Hat.profile s a l) A L = A + Horizon.value (Hat.profile s a l) (2*A) ↔
      charge (KernelLimit.bank ha hl hn) (2*A) ≤ L := by
  rw [Tradeoff.equality (Anchor.bank ha hl hn) hA hL,
    ← threshold (KernelLimit.bank ha hl hn) (show 0 ≤ 2*A by positivity)]
  refine forall_congr' fun d => imp_congr_ctx Iff.rfl (fun hd => ?_)
  rw [RecordLimit.identify ha hl hn (le_trans (by positivity : 0 ≤ 2*A) hd),
    RecordLimit.identify ha hl hn (by positivity : 0 ≤ 2*A)]

theorem plateau (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) :
    Horizon.value (Hat.profile s a l) D = Horizon.value (Hat.profile s a l) (1/16) ↔
      ∀ j, 0 ≤ taps (KernelLimit.bank ha hl hn) D j := by
  have e := budget ha hl hn (show 0 ≤ D/2 by positivity) (le_refl 0)
  rw [Tradeoff.zero (Anchor.bank ha hl hn) (by positivity),
    show 2*(D/2)=D by ring,add_right_inj] at e
  rw [← sign]
  exact eq_comm.trans (e.trans ⟨fun h => le_antisymm h (nonneg _ _),fun h => h.le⟩)

#print axioms threshold
#print axioms sign
#print axioms budget
#print axioms plateau
end
end Periodic.UniDecision
