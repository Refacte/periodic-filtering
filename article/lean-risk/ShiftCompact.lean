import Anchor
import Mathlib.Topology.UniformSpace.Ascoli
namespace Periodic.ShiftCompact
noncomputable section
open Filter Horizon Model Grid Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 1800000
variable {B : ℝ} {u : ℕ → ℝ → ℝ}

/-- Compactness for allowed derivatives with a bound at the origin. -/
theorem derivatives (b : ℝ) : IsCompact {g : C(ℝ,ℝ) | LipschitzWith 1 g ∧ |g 0| ≤ b} := by
  apply ArzelaAscoli.isCompact_of_equicontinuous
  · let s := fun t : ℝ => Icc (-(b+|t|)) (b+|t|)
    have e : ContinuousMap.toFun '' {g : C(ℝ,ℝ) | LipschitzWith 1 g ∧ |g 0| ≤ b} =
        (univ.pi s) ∩ {g : ℝ → ℝ | LipschitzWith 1 g} := by
      ext g
      constructor
      · rintro ⟨h,⟨hl,h0⟩,rfl⟩
        refine ⟨fun t _ => ?_,hl⟩
        have a := hl.dist_le_mul t 0
        simp only [Real.dist_eq,sub_zero,NNReal.coe_one,one_mul] at a
        change -(b+|t|) ≤ h t ∧ h t ≤ b+|t|
        constructor <;> linarith [abs_le.mp a,abs_le.mp h0]
      · rintro ⟨h,hg⟩
        have hl : LipschitzWith 1 g := hg
        have h0 : |g 0| ≤ b := by
          have z := h (0:ℝ) (mem_univ _)
          simpa [s,abs_le] using z
        exact ⟨⟨g,hl.continuous⟩,⟨hl,h0⟩,rfl⟩
    rw [e]
    exact (isCompact_univ_pi (s:=s) (fun _ => isCompact_Icc)).inter_right
      (isClosed_setOf_lipschitzWith 1)
  · intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro y hy i
    have hl : LipschitzWith 1 i.val := i.property.1
    exact lt_of_le_of_lt (hl.dist_le_mul x y) (by simpa [dist_comm x y] using hy)

/-- A bounded initial value and slope suffice for a subsequence converging at
every real argument to a signal of the same class. -/
theorem extract (hd : ∀ n, Differentiable ℝ (u n))
    (hl : ∀ n, LipschitzWith 1 (deriv (u n)))
    (hb : ∀ n, |u n 0| ≤ B ∧ |deriv (u n) 0| ≤ B) :
    ∃ (f : ℝ → ℝ) (φ : ℕ → ℕ), Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧
      StrictMono φ ∧ ∀ t, Tendsto (fun n => u (φ n) t) atTop (𝓝 (f t)) := by
  let g : ℕ → C(ℝ,ℝ) := fun n => ⟨deriv (u n),(hl n).continuous⟩
  have h := (isCompact_Icc (a := -B) (b := B)).prod (derivatives B)
  obtain ⟨⟨a,v⟩,⟨_,hv,_⟩,φ,hφ,ht⟩ := h.tendsto_subseq
      (x:=fun n => (u n 0,g n)) (fun n => ⟨abs_le.mp (hb n).1,hl n,(hb n).2⟩)
  let f := fun t => a + ∫ x in (0:ℝ)..t, v x
  have hf (t : ℝ) : HasDerivAt f (v t) t :=
    (intervalIntegral.integral_hasDerivAt_right (v.continuous.intervalIntegrable _ _)
      (v.continuous.stronglyMeasurableAtFilter _ _) v.continuous.continuousAt).const_add _
  refine ⟨f,φ,fun t => (hf t).differentiableAt,?_,hφ,?_⟩
  · rw [show deriv f = v from funext fun t => (hf t).deriv]
    exact hv
  intro t
  have hlim (x : ℝ) : Tendsto (fun n => g (φ n) x) atTop (𝓝 (v x)) :=
    (continuous_eval_const x).continuousAt.tendsto.comp (show Tendsto (fun n => g (φ n)) atTop (𝓝 v) from continuous_snd.continuousAt.tendsto.comp ht)
  have hi : Tendsto (fun n => ∫ x in (0:ℝ)..t, g (φ n) x) atTop
      (𝓝 (∫ x in (0:ℝ)..t, v x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => B+|x|)
    · exact Eventually.of_forall fun n => (g (φ n)).continuous.aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_
      have a' := (hl (φ n)).dist_le_mul x 0
      simp only [Real.dist_eq,sub_zero,NNReal.coe_one,one_mul] at a'
      change ‖deriv (u (φ n)) x‖ ≤ _
      rw [Real.norm_eq_abs]
      linarith [(hb (φ n)).2,abs_sub_abs_le_abs_sub (deriv (u (φ n)) x) (deriv (u (φ n)) 0)]
    · exact (continuous_const.add continuous_id.abs).intervalIntegrable _ _
    · exact Eventually.of_forall fun x _ => hlim x
  have h0 : Tendsto (fun n => u (φ n) 0) atTop (𝓝 a) := continuous_fst.continuousAt.tendsto.comp ht
  refine (h0.add hi).congr' (Eventually.of_forall fun n => ?_)
  have e : (∫ x in (0:ℝ)..t, g (φ n) x) = u (φ n) t - u (φ n) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hd (φ n) x).hasDerivAt) ((hl (φ n)).continuous.intervalIntegrable _ _)
  rw [e,add_sub_cancel]
#print axioms derivatives
#print axioms extract
end
end Periodic.ShiftCompact