import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Logical consequences of the translated secant inequalities.
Tail index 0 denotes block 2. The analytic secant formula, comparison
of extrapolation errors and optimality certificate are paper inputs.
-/
namespace Filter71.Dominance

/-- A common comparison at max(d₂,dⱼ) suffices even if the supremum of the
tail is not attained. -/
theorem largest {a : ℝ} (h : 0 ≤ a) (tail : ℕ → ℝ) (I J : ℝ → ℝ)
    (incoming : ∀ j, a < tail j → tail 0 ≤ tail j → 0 ≤ I (tail j))
    (compareHeight : ∀ j, 817/1000 * I (tail j) < J (tail j))
    (translated : ∀ j, 0 < tail j → J (tail j) ≤ 0) :
    ∀ j, tail j ≤ a := by
  have aux (j : ℕ) (ht : tail 0 ≤ tail j) : tail j ≤ a := by
    by_contra! hc
    linarith only [incoming j hc ht, compareHeight j, translated j (h.trans_lt hc)]
  intro j
  rcases le_total (tail 0) (tail j) with hj | hj
  · exact aux j hj
  · exact hj.trans (aux 0 le_rfl)

/-- If the first jump vanishes, positive tail levels are uniformly separated
from the positive first depression, including along escaping indices. -/
theorem separation {a : ℝ} (h : 0 < a) (tail : ℕ → ℝ) (J : ℝ → ℝ)
    (dominates : ∀ j, tail j ≤ a) (pos : 0 < J a)
    (cont : ContinuousAt J a)
    (translated : ∀ j, 0 < tail j → J (tail j) ≤ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, tail j ≤ a - ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp cont (J a) pos
  refine ⟨min a δ,lt_min h hδ,fun j => ?_⟩
  by_contra! hj
  have h1 : 0 < tail j := by linarith [min_le_left a δ]
  have h2 : dist (tail j) a < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [dominates j,min_le_right a δ]
  have z := hd h2
  rw [Real.dist_eq,abs_lt] at z
  linarith [translated j h1]

/-- At widths below saturation, any slack at the first contact or a
nonnegative first jump rules out further negative weights. -/
theorem active {D a star β : ℝ} (small : D < star) (bound : a ≤ D)
    (tail γ : ℕ → ℝ) (dominates : ∀ j, tail j ≤ a)
    (firstSign : β < 0 → a = D)
    (sign : ∀ j, γ j < 0 → tail j = D)
    (isolate : 0 ≤ β → a = D → ∀ j, tail j < a)
    (certificate : 0 ≤ β → (∀ j, 0 ≤ γ j) → star ≤ D) :
    β < 0 ∧ a = D := by
  have hb : β < 0 := by
    by_contra! hn
    apply small.not_ge
    apply certificate hn
    intro j
    by_contra! hg
    have he := sign j hg
    have eq : a = D := le_antisymm bound (by linarith [dominates j])
    linarith [isolate hn eq j]
  exact ⟨hb, firstSign hb⟩

/-- Slope bracketing from two exact affine supports. -/
theorem squeeze {x y v w l r : ℝ} (h : x < y)
    (u : w ≤ v+(y-x)*l) (d : v ≤ w+(x-y)*r) :
    r ≤ (w-v)/(y-x) ∧ (w-v)/(y-x) ≤ l := by
  rw [le_div_iff₀ (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> linarith

#print axioms largest
#print axioms separation
#print axioms active
#print axioms squeeze
end Filter71.Dominance
