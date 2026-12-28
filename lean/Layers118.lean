import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

namespace Filter118.Layers
variable {E : Type*} [AddCommGroup E]

-- filtered errors represented by subgroups, index 1 = 63, index 4 = 252
theorem finite (F : ℕ → AddSubgroup E) (T : E → E)
    (ht : ∀ x ∈ F 1, T x ∈ F 1)
    (hz : ∀ z ∈ F 4, z = 0)
    (hr : ∀ x ∈ F 1, ∀ y ∈ F 1, ∀ i : ℕ, 1 ≤ i → i ≤ 3 →
      x-y ∈ F i → T x - T y ∈ F (i+1)) :
    let u := T (T (T 0))
    u ∈ F 1 ∧ T u = u ∧ (∀ v ∈ F 1, T v = v → v = u) := by
  have h0 := (F 1).zero_mem
  have ha := ht 0 h0
  have hb := ht _ ha
  have hc := ht _ hb
  have eq : ∀ v ∈ F 1, T (T (T v)) = T (T (T 0)) := by
    intro v hv
    have h1 := hr v hv 0 h0 1 (by decide) (by decide) ((F 1).sub_mem hv h0)
    have h2 := hr _ (ht v hv) _ ha 2 (by decide) (by decide) h1
    have h3 := hr _ (ht _ (ht v hv)) _ hb 3 (by decide) (by decide) h2
    exact sub_eq_zero.mp (hz _ h3)
  refine ⟨hc,eq _ ha,?_⟩
  intro v hv hv'
  simpa only [hv'] using eq v hv

-- The increment at level one raises every positive level by one.
theorem lift_pair (F : ℕ → AddSubgroup E)
    (B : E →+ E →+ E)
    (hm : ∀ i, ∀ u ∈ F i, ∀ v ∈ F 1, B u v ∈ F (i+1) ∧ B v u ∈ F (i+1))
    (i : ℕ) (x y : E) (hx : x ∈ F 1) (hy : y ∈ F 1) (h : x-y ∈ F i) :
    B x x - B y y ∈ F (i+1) := by
  have a := (hm i _ h _ hx).1
  have b := (hm i _ h _ hy).2
  have e : B x x - B y y = B (x-y) x + B y (x-y) := by
    rw [map_sub,AddMonoidHom.sub_apply,map_sub]
    abel
  rw [e]
  exact (F (i+1)).add_mem a b

#print axioms finite
#print axioms lift_pair
end Filter118.Layers
