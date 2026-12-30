import ContactTurn
import Mathlib.Topology.Order.IntermediateValue
namespace Periodic.SwitchTurn
noncomputable section
open LogStrip Set
set_option maxHeartbeats 1800000

/-- Strict free slack follows from stationarity and a strictly increasing
first-cell contribution when the left height increases at a zero gradient. -/
theorem freeOrder {p q C D l k z w M y : ℝ} (F G : ℝ → ℝ → ℝ) (step : p < q)
    (left : C + (p-1/2)*l ≤ D + (p-1/2)*k)
    (right : D + (q-1/2)*k ≤ C + (q-1/2)*l)
    (unique : l = k → C = D → z = w)
    (fp : F l z + (p-1/2) = 0) (fq : F k w + (q-1/2) = 0)
    (gp : G l z = 0) (gq : G k w = 0)
    (strict : k < l → G k w < G l w)
    (mono : Monotone (G l)) :
    k < l ∧ z < w ∧ M+2*z-l-y < M+2*w-k-y := by
  have hl := ContactTurn.compareLeft step left right
  have h : k < l := by
    rcases hl.eq_or_lt with e|e
    · subst k
      have v := unique rfl (by linarith)
      rw [v] at fp
      linarith
    · exact e
  have j : z < w := by
    by_contra! hw
    linarith [strict h,mono hw]
  exact ⟨h,j,by linarith⟩

def Control (W : ℝ → ℝ) (K x y : ℝ) : Prop :=
  gap (W x) (W y) ≤ K * gap x y

theorem merge {W : ℝ → ℝ} {K x y z : ℝ}
    (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z)
    (a : Control W K x y) (b : Control W K y z) :
    Control W K x z := by
  have hy := hx.trans_le xy
  have add : gap x z = gap x y + gap y z := by
    unfold gap
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx (xy.trans yz))),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hx xy)),
      abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hy yz))]
    ring
  unfold Control at *
  rw [add,mul_add]
  exact (abs_sub_le _ (Real.log (W y)) _).trans (add_le_add a b)

theorem splitTurn {W T : ℝ → ℝ} {K x z : ℝ}
    (hx : 0 < x) (xz : x ≤ z)
    (hc : ContinuousOn T (Icc x z))
    (left : ∀ y ∈ Icc x z, T y ≤ 0 → Control W K x y)
    (right : ∀ y ∈ Icc x z, 0 ≤ T y → Control W K y z) :
    Control W K x z := by
  by_cases h : T z ≤ 0
  · exact left z (right_mem_Icc.mpr xz) h
  by_cases j : 0 ≤ T x
  · exact right x (left_mem_Icc.mpr xz) j
  obtain ⟨y,hy,e⟩ := intermediate_value_Icc xz hc
    (show (0:ℝ) ∈ Icc (T x) (T z) from ⟨le_of_not_ge j, le_of_not_ge h⟩)
  exact merge hx hy.1 hy.2 (left y hy e.le) (right y hy e.ge)

theorem glue {W S Z : ℝ → ℝ} {K p q : ℝ}
    (hp : 0 < p) (step : p ≤ q)
    (sm : MonotoneOn S (Icc p q))
    (sc : ContinuousOn S (Icc p q)) (zc : ContinuousOn Z (Icc p q))
    (bind : ∀ y ∈ Icc p q, S y ≤ 0 → Control W K p y)
    (neg : ∀ x ∈ Icc p q, ∀ y ∈ Icc x q, 0 ≤ S x → Z y ≤ 0 → Control W K x y)
    (pos : ∀ y ∈ Icc p q, 0 ≤ S y → 0 ≤ Z y → Control W K y q) :
    Control W K p q := by
  apply splitTurn hp step sc bind
  intro x hx hs
  have sub : Icc x q ⊆ Icc p q := fun _ h => ⟨hx.1.trans h.1,h.2⟩
  apply splitTurn (hp.trans_le hx.1) hx.2 (zc.mono sub)
  · intro y hy hz
    exact neg x hx y hy hs hz
  · intro y hy hz
    exact pos y (sub hy) (hs.trans (sm hx (sub hy) hy.1)) hz

#print axioms freeOrder
#print axioms merge
#print axioms splitTurn
#print axioms glue
end
end Periodic.SwitchTurn
