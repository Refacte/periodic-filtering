import ShiftCompact
import ShiftTrunc
namespace Periodic.ShiftLimit
noncomputable section
open Filter Horizon Model Grid Set MeasureTheory
open scoped Topology
set_option maxHeartbeats 1800000
variable {p : ℝ → ℝ} {A W c : ℝ} {y : Path} {R : Path → ℝ}

/-- Compact passage for arbitrarily shifted boxes. The two initial observations
give the required common bound. No observation norm bound is needed. -/
theorem passage (hp : Anchor.Normal p)
    (h : ∀ᶠ N : ℕ in atTop, ∃ u : ℝ → ℝ, Differentiable ℝ u ∧ LipschitzWith 1 (deriv u) ∧
      (∀ i : ℕ, i ≤ N → y i - 2*A ≤ u i ∧ u i ≤ y i) ∧
      c ≤ ∫ t in (0:ℝ)..(N:ℝ), u t * p t) :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧
      (∀ i : ℕ, y i - 2*A ≤ f i ∧ f i ≤ y i) ∧ c ≤ target p f := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  let N := fun n : ℕ => n+m+1
  choose u hd hl hs hi using fun n : ℕ => hm (N n) (by unfold N; omega)
  have hb := fun n => ShiftTrunc.anchors (hd n) (hl n) (by unfold N; omega : 1 ≤ N n) (hs n)
  obtain ⟨f,φ,hf,hg,hφ,ht⟩ := ShiftCompact.extract hd hl hb
  have hN : Tendsto (fun n => N (φ n)) atTop atTop :=
    tendsto_atTop_mono (fun n => by unfold N; omega) hφ.tendsto_atTop
  refine ⟨f,hf,hg,?_,?_⟩
  · intro j
    refine isClosed_Icc.mem_of_tendsto (ht j) ?_
    filter_upwards [hN.eventually (eventually_ge_atTop j)] with n hn
    exact hs (φ n) j hn
  · have z := ShiftTrunc.integrals hp (u:=fun n => u (φ n))
      (fun n => hd (φ n)) (fun n => hl (φ n)) (fun n => hb (φ n)) hN ht
    exact ge_of_tendsto z (Eventually.of_forall fun n => hi (φ n))

theorem lower (hp : Anchor.Normal p) (hr : Reversal.valid p A R W)
    (h : ∀ᶠ N : ℕ in atTop, ∃ u : ℝ → ℝ, Differentiable ℝ u ∧ LipschitzWith 1 (deriv u) ∧
      (∀ i : ℕ, i ≤ N → y i - 2*A ≤ u i ∧ u i ≤ y i) ∧
      c ≤ ∫ t in (0:ℝ)..(N:ℝ), u t * p t) :
    A+c-W ≤ R y := by
  obtain ⟨f,hf,hl,hs,hc⟩ := passage hp h
  let g := fun t => f t + A
  have hd (x : ℝ) : HasDerivAt g (deriv f x) x := (hf x).hasDerivAt.add_const A
  have hg : LipschitzWith 1 (deriv g) := by
    rw [show deriv g = deriv f from funext fun t => (hd t).deriv]
    exact hl
  have hy : ∀ j : ℕ, |y j - g j| ≤ A := by
    intro j
    obtain ⟨a,b⟩ := hs j
    unfold g
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have e : target p g = target p f + A := by
    unfold target g
    simp only [add_mul]
    rw [integral_add (hp.all f hf hl) (hp.finite.const_mul A),integral_const_mul,hp.one,mul_one]
  have q := (abs_le.mp (Reversal.apply_data hr (restrict (fun t => (hd t).differentiableAt) hg) hy)).1
  linarith
#print axioms passage
#print axioms lower
end
end Periodic.ShiftLimit