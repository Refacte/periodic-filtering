import Frame

namespace Periodic.Attain
noncomputable section
open Grid Frame Quartic
set_option maxHeartbeats 1600000

variable {P : Physical.Cells} {N : ℕ} {D : ℝ}

theorem continuous_cost (P : Physical.Cells) (i : ℕ) (hc : Continuous (P i)) :
    Continuous (fun x : Path => Physical.cost P x i) := by
  let f := fun (x : Path) (t : ℝ) => |Physical.kernel (P i) (x i) (x (i+1)) t|
  have h : Continuous (Function.uncurry f) := by
    have h' := Physical.primitive_cont (Physical.primitive_cont hc)
    change Continuous (fun p : Path × ℝ => |Physical.primitive (Physical.primitive (P i)) p.2 +
      p.1 i + (p.1 (i+1) - p.1 i - Physical.primitive (Physical.primitive (P i)) 1) * p.2|)
    exact ((h'.comp continuous_snd).add ((continuous_apply i).comp continuous_fst) |>.add
      (((((continuous_apply (i+1)).comp continuous_fst).sub
        ((continuous_apply i).comp continuous_fst)).sub continuous_const).mul continuous_snd)).abs
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=f) (s:=fun _ => 1) (a₀:=0) h continuous_const

theorem continuous_objective (hp : ∀ i < N, Continuous (P i)) (D : ℝ) :
    Continuous (J P N D) := by
  unfold J smooth
  refine Continuous.add (continuous_finset_sum _ fun i hi => continuous_cost P i
    (hp i (Finset.mem_range.mp hi))) (continuous_const.mul (continuous_finset_sum _ ?_))
  intro i _
  have h : Continuous (fun x : Path => tap P N x i) := by
    unfold tap
    by_cases h : i < N <;> by_cases h' : 0 < i <;> simp only [h,h',if_true,if_false] <;> fun_prop
  exact h.neg.max continuous_const

theorem single (hD : 0 ≤ D) (P : Physical.Cells) (x : Path) {i : ℕ} (hi : i < N) :
    Physical.cost P x i ≤ J P N D x := by
  unfold J smooth
  apply le_add_of_le_of_nonneg
  · exact Finset.single_le_sum (f:=Physical.cost P x) (fun j _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)) (Finset.mem_range.mpr hi)
  · exact mul_nonneg hD (Finset.sum_nonneg (fun j _ => (Risk.loss_bounds _).1))

theorem coercive (hp : ∀ i < N, Continuous (P i)) (hD : 0 ≤ D)
    (x : Path) (hx : J P N D x ≤ J P N D 0) {i : ℕ} (hi : i < N) :
    |x i| ≤ 8 * J P N D 0 := by
  have hc : Continuous (Physical.kernel (P i) 0 0) :=
    continuous_iff_continuousAt.mpr fun t => (Physical.kernel_deriv (hp i hi) 0 0 t).continuousAt
  have h := Local.left_chord hc (x i) (x (i+1))
  have h₁ := single hD P x hi
  have h₂ := single hD P 0 hi
  rw [Physical.by_height] at h₁ h₂
  change Local.normCell (Physical.kernel (P i) 0 0) (x i) (x (i+1)) ≤ _ at h₁
  change Local.normCell (Physical.kernel (P i) 0 0) 0 0 ≤ _ at h₂
  linarith only [h,h₁,h₂,hx]

/-- Every point no more expensive than the zero trial lies in a closed
product of bounded intervals, with the prescribed coordinates pinned. -/
theorem minimum {N : ℕ} (_hN : 1 ≤ N) {D : ℝ} (hD : 0 ≤ D)
    {P : Physical.Cells} (hp : ∀ i < N, Continuous (P i)) :
    ∃ x : Path, admits N x ∧ ∀ y, admits N y → J P N D x ≤ J P N D y := by
  let b := 8 * J P N D 0
  let box (i : ℕ) := if i = 0 ∨ N ≤ i then Set.Icc (0:ℝ) 0 else Set.Icc (-b) b
  have cm : IsCompact (Set.univ.pi box) := by
    apply isCompact_univ_pi
    intro i
    unfold box
    split <;> exact isCompact_Icc
  have inside (x : Path) (ha : admits N x) (h : J P N D x ≤ J P N D 0) :
      x ∈ Set.univ.pi box := by
    intro i _
    by_cases e : i = 0 ∨ N ≤ i
    · have h₀ : x i = 0 := by
        rcases e with rfl|hi
        · exact ha.1
        · exact ha.2 i hi
      simp [box,e,h₀]
    · rw [show box i = Set.Icc (-b) b from if_neg e]
      exact abs_le.mp (coercive hp hD x h (show i < N by omega))
  have hz := inside 0 ⟨rfl,fun _ _ => rfl⟩ le_rfl
  obtain ⟨x,hx,hm⟩ := cm.exists_isMinOn ⟨_,hz⟩ (continuous_objective hp D).continuousOn
  have ends (i : ℕ) (e : i = 0 ∨ N ≤ i) : x i = 0 := by
    have hh := hx i (Set.mem_univ _)
    rw [show box i = Set.Icc 0 0 from if_pos e] at hh
    exact le_antisymm hh.2 hh.1
  refine ⟨x,⟨ends 0 (Or.inl rfl),fun i hi => ends i (Or.inr hi)⟩,?_⟩
  intro y hy
  rcases le_total (J P N D y) (J P N D 0) with h|h
  · exact hm (inside y hy h)
  · exact (hm hz).trans h

#print axioms continuous_cost
#print axioms continuous_objective
#print axioms single
#print axioms coercive
#print axioms minimum
end
end Periodic.Attain
