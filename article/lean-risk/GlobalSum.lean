import Frame

namespace Periodic.GlobalSum
noncomputable section
variable {p f : ℝ → ℝ}

theorem identity (hp : Continuous p) (hf : Continuous f) (N : ℕ) :
    (∫ t in (0:ℝ)..(N:ℝ), f t * p t) =
      ∑ i ∈ Finset.range N, Physical.mass (Physical.cells p) (Physical.cells f) i := by
  have h := hf.mul hp
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (∫ t in (N:ℝ)..((N:ℝ)+1), f t * p t) =
        Physical.mass (Physical.cells p) (Physical.cells f) N := by
      simpa only [Physical.mass,Physical.cells,add_zero] using
        (intervalIntegral.integral_comp_add_left (a:=0) (b:=1)
          (fun t => f t * p t) (N:ℝ)).symm
    rw [Nat.cast_succ,Finset.sum_range_succ,← ih,← e]
    exact (intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable _ _)
      (h.intervalIntegrable _ _)).symm

theorem apply_cells (hp : Continuous p) (hf : Continuous f) (N : ℕ)
    (F : Physical.Cells) (h : ∀ i < N, ∀ t ∈ Set.Icc (0:ℝ) 1, f ((i:ℝ)+t) = F i t) :
    (∫ t in (0:ℝ)..(N:ℝ), f t * p t) =
      ∑ i ∈ Finset.range N, Physical.mass (Physical.cells p) F i := by
  rw [identity hp hf N]
  apply Finset.sum_congr rfl
  intro i hi
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  exact congrArg (fun x => x * p ((i:ℝ)+t)) (h i (Finset.mem_range.mp hi) t ht)

#print axioms identity
#print axioms apply_cells
end
end Periodic.GlobalSum
