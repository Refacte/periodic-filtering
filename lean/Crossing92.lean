import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter92.Crossing92
set_option maxHeartbeats 1200000

open Set

/- Tilted minima suffice, even with nonunique active seeds. The two
   step hypotheses follow from strict partial slope bounds at active seeds. -/
theorem envelope {g : ℝ → ℝ} {a b η : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn g (Icc a b))
    (right : ∀ x ∈ Icc a b, x < b →
      ∃ y ∈ Icc a b, g y - η*y < g x - η*x)
    (left : ∀ x ∈ Icc a b, a < x →
      ∃ y ∈ Icc a b, g y + η*y < g x + η*x) :
    |g b - g a| ≤ η*(b-a) := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have h : ContinuousOn (fun x : ℝ => η*x) (Icc a b) :=
    continuousOn_const.mul continuousOn_id
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,ha⟩ (hc.sub h)
  obtain ⟨v, hv, kmin⟩ := isCompact_Icc.exists_isMinOn ⟨a,ha⟩ (hc.add h)
  have hu' : u = b := by
    by_contra e
    obtain ⟨w, hw, he⟩ := right u hu (lt_of_le_of_ne hu.2 e)
    exact (not_lt_of_ge (hmin hw)) he
  have hv' : v = a := by
    by_contra e
    obtain ⟨w, hw, he⟩ := left v hv (lt_of_le_of_ne hv.1 (Ne.symm e))
    exact (not_lt_of_ge (kmin hw)) he
  subst u v
  have p : g b - η*b ≤ g a - η*a := hmin ha
  have q : g a + η*a ≤ g b + η*b := kmin hb
  rw [abs_le]
  constructor <;> linarith

theorem decreasingGap {p₁ p₂ q₁ q₂ l₁ l₂ m₁ m₂ h : ℝ}
    (first : |(q₁-m₁)-(p₁-l₁)| ≤ h)
    (second : |(q₂-m₂)-(p₂-l₂)| ≤ h)
    (lead : m₂ - m₁ < l₂ - l₁ - 2*h) : q₂ - q₁ < p₂ - p₁ := by
  linarith [(abs_le.mp first).1, (abs_le.mp second).2]

theorem rootUnique {gap : ℝ → ℝ} {a b x y : ℝ}
    (hd : StrictAntiOn gap (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (gx : gap x = 0) (gy : gap y = 0) : x = y :=
  hd.injOn hx hy (gx.trans gy.symm)

theorem orbitLog {f d u R Rnext : ℝ} (hf : f ≠ 0)
    (h : f * Rnext = f * R + d + u*R) :
    Rnext - R = d/f + u/f*R := by
  field_simp
  linarith

theorem rootCorrection {Δ J e σ k rem : ℝ}
    (h : J*Δ - J*σ*e*(1+k*Δ) = rem) :
    J*(Δ-σ*e-k*σ^2*e^2) = rem + J*σ*e*k*(Δ-σ*e) := by
  linear_combination h

theorem productShift {Δ J e σ k rem : ℝ}
    (h : J*Δ - J*σ*e*(1+k*Δ) = rem)
    (hn : J ≠ 0) (hs : 1-σ*e*k ≠ 0) :
    Δ-σ*e-k*σ^2*e^2 = (rem/J + k^2*σ^3*e^3)/(1-σ*e*k) := by
  field_simp
  linear_combination h

#print axioms envelope
#print axioms decreasingGap
#print axioms rootUnique
#print axioms orbitLog
#print axioms rootCorrection
#print axioms productShift

end Filter92.Crossing92
end
