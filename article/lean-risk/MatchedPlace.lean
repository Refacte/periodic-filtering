import MatchedSmall
import CriticalCompare
namespace Periodic.MatchedPlace
open MatchedOrbit CriticalRate CriticalRoot EscapeLimit Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {v t : ℝ} {s : ℕ}

theorem shift_height (v : ℝ) (s j : ℕ) :
    y v (x v s) j = EscapeOrbit.yval v (j+s) := by
  induction j with
  | zero => rw [CriticalRate.init, Nat.zero_add, x]; ring
  | succ j ih =>
    rw [CriticalRate.succ, ih, Nat.succ_add, EscapeOrbit.yval]
    rfl

theorem rate (hv : 0 ≤ v) (hu : v ≤ 1/10) (hs : 4/5 ≤ x v s) :
    g v (x v s) = (2:ℝ)^s * G v := by
  apply tendsto_nhds_unique (CriticalRate.limit hv hu hs)
  have h := (tendsto_add_atTop_iff_nat s).mpr (EscapeLimit.limit hv)
  apply (h.const_mul ((2:ℝ)^s)).congr'
  filter_upwards with j
  unfold CriticalRate.scaled EscapeLimit.scaled
  rw [shift_height, pow_add]
  field_simp

/-- All data required for the matching argument, extracted from the
    physical escape condition alone. -/
theorem place (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hs : 20 ≤ s+2)
    (he : G v = t/2^(s+2)) :
    0 < v ∧ v ≤ 1/10 ∧ 4/5 ≤ x v s ∧ x v s ≤ r t ∧
    r t ≤ 23/10 ∧ r t - x v s ≤ 5*v/8 := by
  obtain ⟨hl,hu⟩ := MatchedSmall.parameter hv ht ht' hs he
  have hz := MatchedSmall.location hv hu ht he
  have hg : g v (x v s) = t/4 := by
    rw [rate hv hu hz, he, pow_add]
    field_simp
    ring
  obtain ⟨h1,h2⟩ := CriticalCompare.critical hv hu ht ht' hz hg
  exact ⟨hl,hu,hz,sub_nonneg.mp h1,(spec ht ht').2.1.le,h2⟩

#print axioms shift_height
#print axioms rate
#print axioms place
end
end Periodic.MatchedPlace

