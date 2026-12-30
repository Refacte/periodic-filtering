import Theory
namespace Periodic.ShapeCore
noncomputable section
open MeasureTheory Set Physical
set_option maxHeartbeats 1200000

variable {p : ℝ → ℝ}

theorem cell (hp : Continuous p) (x y : ℝ) :
    Local.Cell (kernel p x y) (deriv (kernel p x y)) p := by
  have e : cells p 0 = p := by ext; simp [cells]
  simpa only [Theory.K,e] using Theory.kernel hp 0 x y

theorem roots (hp : Continuous p) (hp' : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t) (x y : ℝ) :
    {t ∈ Icc (0:ℝ) 1 | kernel p x y t = 0}.Finite := by
  let s := {t ∈ Icc (0:ℝ) 1 | kernel p x y t = 0}
  change s.Finite
  by_cases h : ∃ a ∈ s, ∃ b ∈ s, a < b
  · obtain ⟨a,ha,b,hb,hab⟩ := h
    apply ((finite_singleton b).insert a).subset
    intro t ht
    obtain ⟨z,hz,e⟩ := Local.divided (cell hp x y) ha.1.1 hb.1.2 hab ha.2 hb.2 t ht.1
    have : p z / 2 * (t-a) * (t-b) = 0 := e.symm.trans ht.2
    have he := (div_pos (hp' z hz) (by norm_num : (0:ℝ) < 2)).ne'
    simpa only [mul_eq_zero,he,false_or,sub_eq_zero,mem_insert_iff,mem_singleton_iff] using this
  · apply Set.Subsingleton.finite
    intro a ha b hb
    exact le_antisymm (le_of_not_gt (fun hl => h ⟨b,hb,a,ha,hl⟩))
      (le_of_not_gt (fun hl => h ⟨a,ha,b,hb,hl⟩))

theorem nonzero (hp : Continuous p) (hp' : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t) (x y : ℝ) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioc (0:ℝ) 1), kernel p x y t ≠ 0 := by
  rw [ae_restrict_iff' measurableSet_Ioc,ae_iff]
  apply measure_mono_null _ ((roots hp hp' x y).measure_zero volume)
  intro t ht
  change ¬(t ∈ Ioc (0:ℝ) 1 → kernel p x y t ≠ 0) at ht
  have ht' := Classical.not_imp.mp ht
  exact ⟨⟨ht'.1.1.le,ht'.1.2⟩,not_not.mp ht'.2⟩

#print axioms cell
#print axioms roots
#print axioms nonzero
end
end Periodic.ShapeCore
