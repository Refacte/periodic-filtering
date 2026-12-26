import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter93.Orbit
open Filter Topology
set_option maxHeartbeats 1200000

/- Logarithms of possibly negative heights use log |x| in ℝ. -/
theorem centeredRate {y μ : ℝ → ℝ} {dy dμ x : ℝ} (n : ℕ)
    (hy : HasDerivAt y dy x) (hm : HasDerivAt μ dμ x)
    (hny : y x ≠ 0) (hnm : μ x ≠ 0) :
    HasDerivAt (fun t => Real.log (y t) - n * Real.log (μ t))
      (dy / y x - n * (dμ / μ x)) x :=
  (hy.log hny).sub ((hm.log hnm).const_mul (n : ℝ))

/- Exact tail of the increment majorant C(n+1)ρ^n. -/
def tail (C ρ : ℝ) (n : ℕ) : ℝ := C * ((1-ρ) * (n * ρ^n) + ρ^n)/(1-ρ)^2

theorem tailStep {C ρ : ℝ} (hρ : ρ < 1) (n : ℕ) :
    tail C ρ n - tail C ρ (n+1) = C * (n+1) * ρ^n := by
  have h : 1-ρ ≠ 0 := sub_ne_zero.mpr hρ.ne'
  unfold tail
  rw [Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp
  ring

theorem tailVanish {C ρ : ℝ} (hn : 0 ≤ ρ) (hl : ρ < 1) :
    Tendsto (tail C ρ) atTop (𝓝 0) := by
  have h₁ := tendsto_self_mul_const_pow_of_lt_one hn hl
  have h₂ := tendsto_pow_atTop_nhds_zero_of_lt_one hn hl
  simpa only [mul_zero, add_zero, zero_div, tail] using
    ((((h₁.const_mul (1-ρ)).add h₂).const_mul C).div_const ((1-ρ)^2))

theorem rateDiameter {C ρ : ℝ} (hl : ρ < 1) {u : ℕ → ℝ}
    (h : ∀ n : ℕ, |u (n+1)-u n| ≤ C*(n+1)*ρ^n)
    {n m : ℕ} (hnm : n ≤ m) :
    dist (u n) (u m) ≤ tail C ρ n - tail C ρ m := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    have hd : dist (u k) (u (k+1)) ≤ tail C ρ k - tail C ρ (k+1) := by
      rw [dist_comm, Real.dist_eq, tailStep hl]
      exact h k
    exact (dist_triangle (u n) (u k) (u (k+1))).trans (by linarith)

theorem amplitudeLimit {C ρ : ℝ} (hc : 0 ≤ C) (hn : 0 ≤ ρ) (hl : ρ < 1)
    {u : ℕ → ℝ} (h : ∀ n : ℕ, |u (n+1)-u n| ≤ C*(n+1)*ρ^n) :
    ∃ a : ℝ, ∀ n : ℕ, dist a (u n) ≤ tail C ρ n := by
  have ht : Tendsto (tail C ρ) atTop (𝓝 0) := tailVanish hn hl
  have hnm (n m : ℕ) (he : n ≤ m) : dist (u n) (u m) ≤ tail C ρ n := by
    have hp : 0 ≤ tail C ρ m := by
      have hr := sub_pos.mpr hl
      unfold tail
      positivity
    exact (rateDiameter hl h he).trans (sub_le_self _ hp)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' _ hnm ht)
  refine ⟨a, fun n => ?_⟩
  rw [dist_comm]
  apply le_of_tendsto (tendsto_const_nhds.dist ha)
  exact (eventually_ge_atTop n).mono (fun m hm => hnm n m hm)

theorem amplitudeDerivative {C ρ : ℝ} (hc : 0 ≤ C) (hn : 0 ≤ ρ) (hl : ρ < 1)
    {s : Set ℝ} (hs : IsOpen s) {g : ℝ → ℝ} {f u : ℕ → ℝ → ℝ}
    (hf : ∀ n x, x ∈ s → HasDerivAt (f n) (u n x) x)
    (hg : ∀ x ∈ s, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (h : ∀ x ∈ s, ∀ n : ℕ, |u (n+1) x - u n x| ≤ C*(n+1)*ρ^n) :
    ∃ a : ℝ → ℝ, (∀ x ∈ s, HasDerivAt g (a x) x) ∧
      ∀ x ∈ s, ∀ n : ℕ, dist (a x) (u n x) ≤ tail C ρ n := by
  have H (x : ℝ) : ∃ a : ℝ, x ∈ s → ∀ n : ℕ, dist a (u n x) ≤ tail C ρ n := by
    by_cases hx : x ∈ s
    · obtain ⟨a, ha⟩ := amplitudeLimit (u := fun n => u n x) hc hn hl (h x hx)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun he => (hx he).elim⟩
  let a := fun x => (H x).choose
  have ha : ∀ x ∈ s, ∀ n : ℕ, dist (a x) (u n x) ≤ tail C ρ n :=
    fun x => (H x).choose_spec
  have hu : TendstoUniformlyOn u a atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (tail C ρ) atTop (𝓝 0) := tailVanish hn hl
    exact (ht.eventually (gt_mem_nhds hε)).mono (fun n ht' x hx =>
      lt_of_le_of_lt (ha x hx n) ht')
  exact ⟨a, fun _ hx => hasDerivAt_of_tendstoUniformlyOn hs hu
      (Eventually.of_forall hf) hg hx, ha⟩
 
/- Write d = λ_N - λ₀, a = (log A)'(λ₀), σ = -C / J and e = y_N(λ₀).
   Inputs are the price and log-orbit expansions with explicit residuals.
   L is half the second derivative of the leading price difference. -/
theorem secondDecomposition {J L σ a η D C₁ d e b u w k n : ℝ}
    (he : e ≠ 0) (hj : J ≠ 0) (hk : d = k * e)
    (hw : w = 1 + (n*η + a)*d + b*e)
    (hp : J*d + L*d^2 - J*σ*(e*w) + C₁*d*(e*w) + D*(e*w)^2 + u*e^2 = 0) :
    (d-σ*e)/e^2 - n*η*σ^2 =
      σ*η*(n*(k-σ)) + σ*a*k + σ*b - (L*k^2 + C₁*k*w + D*w^2 + u)/J := by
  subst d
  field_simp
  apply mul_left_cancel₀ he
  linear_combination hp + J*σ*e*hw

theorem secondLimit {J L σ a η D C₁ : ℝ}
    {d e b u w k : ℕ → ℝ} (hj : J ≠ 0)
    (he : ∀ᶠ n in atTop, e n ≠ 0)
    (hk : ∀ᶠ n in atTop, d n = k n * e n)
    (hw : ∀ᶠ n in atTop, w n = 1 + (n*η + a)*d n + b n*e n)
    (hp : ∀ᶠ n in atTop,
      J*d n + L*(d n)^2 - J*σ*(e n*w n) + C₁*d n*(e n*w n) +
      D*(e n*w n)^2 + u n*(e n)^2 = 0)
    (hκ : Tendsto k atTop (𝓝 σ)) (hρ : Tendsto w atTop (𝓝 1))
    (hβ : Tendsto b atTop (𝓝 0)) (hυ : Tendsto u atTop (𝓝 0))
    (hN : Tendsto (fun n => n * (k n-σ)) atTop (𝓝 0)) :
    Tendsto (fun n => (d n-σ*e n)/(e n)^2 - n*η*σ^2) atTop
      (𝓝 (a*σ^2 - (L*σ^2+C₁*σ+D)/J)) := by
  have eq : (fun n => (d n-σ*e n)/(e n)^2 - n*η*σ^2) =ᶠ[atTop]
      (fun n => σ*η*(n*(k n-σ)) + σ*a*k n + σ*b n -
        (L*(k n)^2 + C₁*k n*w n + D*(w n)^2 + u n)/J) := by
    filter_upwards [he, hk, hw, hp] with n h₁ h₂ h₃ h₄
    exact secondDecomposition h₁ hj h₂ h₃ h₄
  apply (tendsto_congr' eq).mpr
  have H := (((hN.const_mul (σ*η)).add (hκ.const_mul (σ*a))).add (hβ.const_mul σ)).sub
    ((((((hκ.pow 2).const_mul L).add ((hκ.const_mul C₁).mul hρ)).add
      ((hρ.pow 2).const_mul D)).add hυ).div_const J)
  rw [show σ*η*0 + σ*a*σ + σ*0 -
         (L*σ^2 + C₁*σ*1 + D*1^2 + 0)/J = a*σ^2-(L*σ^2+C₁*σ+D)/J by ring] at H
  exact H

#print axioms centeredRate
#print axioms tailStep
#print axioms tailVanish
#print axioms rateDiameter
#print axioms amplitudeLimit
#print axioms amplitudeDerivative
#print axioms secondDecomposition
#print axioms secondLimit

end Filter93.Orbit
end
