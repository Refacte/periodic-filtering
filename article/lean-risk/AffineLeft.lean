import Glue

namespace Periodic.AffineLeft
noncomputable section
open Glue Filter

variable {f v : ℝ → ℝ}

/-- Complete the half-line input by its tangent at the origin. Its derivative
on the whole real line is the prescribed velocity after clamping at zero. -/
theorem tangent (hf : ∀ x ∈ Set.Ici (0:ℝ), HasDerivWithinAt f (v x) (Set.Ici 0) x) :
    ∃ g : ℝ → ℝ, (∀ x, HasDerivAt g (v (max x 0)) x) ∧
      (∀ x ∈ Set.Ici (0:ℝ), g x = f x) := by
  let a := fun t : ℝ => v 0 * t + f 0
  let g := splice 0 a f
  have h : a 0 = f 0 := by simp [a]
  have ha (t : ℝ) : HasDerivAt a (v 0) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (v 0)).add_const (f 0))
  have eq (x : ℝ) (hx : x ∈ Set.Ici (0:ℝ)) : g x = f x := last h x hx
  have hr (x : ℝ) (hx : x ∈ Set.Ici (0:ℝ)) :
      HasDerivWithinAt g (v x) (Set.Ici 0) x :=
    (hf x hx).congr_of_mem eq hx
  refine ⟨g,?_,eq⟩
  intro x
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [max_eq_right hx.le]
    apply (ha x).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with t ht
    exact first _ (le_of_lt ht)
  · rw [max_self]
    have hl : HasDerivWithinAt g (v 0) (Set.Iic 0) 0 :=
      (ha 0).hasDerivWithinAt.congr_of_mem (fun t ht => first t ht) (Set.mem_Iic.mpr le_rfl)
    simpa only [Set.Iic_union_Ici,hasDerivWithinAt_univ] using
      hl.union (hr 0 (Set.mem_Ici.mpr le_rfl))
  · rw [max_eq_left hx.le]
    exact (hr x (Set.mem_Ici.mpr hx.le)).hasDerivAt (Ici_mem_nhds hx)

theorem extend (hf : ∀ x ∈ Set.Ici (0:ℝ), HasDerivWithinAt f (v x) (Set.Ici 0) x)
    (hv : LipschitzOnWith 1 v (Set.Ici 0)) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ LipschitzWith 1 (deriv g) ∧
      ∀ x ∈ Set.Ici (0:ℝ), g x = f x := by
  obtain ⟨g,hd,eq⟩ := tangent hf
  refine ⟨g,fun x => (hd x).differentiableAt,?_,eq⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [(hd x).deriv,(hd y).deriv]
  have clamp : LipschitzWith 1 (fun x : ℝ => max x 0) := LipschitzWith.id.max_const 0
  have h := hv.dist_le_mul (max x 0) (Set.mem_Ici.mpr (le_max_right x 0))
    (max y 0) (Set.mem_Ici.mpr (le_max_right y 0))
  exact h.trans (by simpa only [NNReal.coe_one,one_mul] using clamp.dist_le_mul x y)

#print axioms tangent
#print axioms extend
end
end Periodic.AffineLeft
