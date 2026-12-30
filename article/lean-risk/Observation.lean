import UniStrong
import Worst
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
namespace Periodic.Observation
noncomputable section
open Grid KernelLimit Filter UniStrong
open scoped Topology
set_option maxHeartbeats 2000000
abbrev Hist := BoundedContinuousFunction ℕ ℝ
variable {p : ℝ → ℝ} {x z : Path} {D : ℝ}

theorem size (y : Hist) (i : ℕ) : |y i| ≤ ‖y‖ := by
  simpa only [Real.norm_eq_abs] using y.norm_coe_le_norm i

theorem applied (hx : Summable x) (y : Hist) :
    |Worst.estimate x y| ≤ (∑' i, |x i|)*‖y‖ := by
  have hs := Worst.noise hx (size y)
  rw [← tsum_mul_right]
  have ht := norm_tsum_le_tsum_norm hs.norm
  simp only [Real.norm_eq_abs] at ht
  exact ht.trans (hs.abs.tsum_le_tsum
    (fun i => by rw [abs_mul];exact mul_le_mul_of_nonneg_left (size y i) (abs_nonneg _))
    (hx.abs.mul_right _))

def tapMap (x : Path) (hx : Summable x) : Hist →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun y => Worst.estimate x y
       map_add' := by
        intro y z
        unfold Worst.estimate
        simp only [BoundedContinuousFunction.add_apply,mul_add]
        exact (Worst.noise hx (size y)).tsum_add (Worst.noise hx (size z))
       map_smul' := by
        intro a y
        change (∑' i, x i * (a*y i)) = a * ∑' i, x i * y i
        rw [← tsum_mul_left]
        exact tsum_congr (fun i => by ring) } : Hist →ₗ[ℝ] ℝ)
    (∑' i, |x i|) (fun y => by rw [Real.norm_eq_abs]; exact applied hx y)

theorem pairing (hx : Summable x) (hz : Summable z) (y : Hist) :
    |Worst.estimate x y-Worst.estimate z y| ≤ gap x z * ‖y‖ := by
  have h := applied (hx.sub hz) y
  unfold Worst.estimate at *
  rw [← (Worst.noise hx (size y)).tsum_sub (Worst.noise hz (size y))]
  simpa only [Pi.sub_apply,sub_mul,gap] using h

theorem norm_bound (h : Regular p) (hD : 0 ≤ D) (hz : Infimum.full z) :
    (∑' i, |z i|) ≤ 4*(Objective.J p z D + Objective.J p 0 D) := by
  have h0 : Summable (0 : Path) := summable_zero
  have h₁ := rows h D hz.1
  have h₂ := rows h D h0
  rw [← price h D hz.1, ← price h D h0, cost, cost, ← h₁.tsum_add h₂, ← tsum_mul_left]
  exact hz.1.abs.tsum_le_tsum (UniDirect.chord h hD z) ((h₁.add h₂).mul_left 4)

abbrev beta (p : ℝ → ℝ) (x : Path) := Moments.weights (Hat.hat p) x
abbrev opt (p : ℝ → ℝ) (D : ℝ) := Objective.optimum p Infimum.full D
theorem growth (h : Regular p) (hD : 0 ≤ D) (hx : Infimum.full x)
    (he : Objective.J p x D = opt p D) (hz : Infimum.full z) :
    gap (beta p z) (beta p x) ≤ 16*(Objective.J p z D - opt p D) +
      32*(opt p D + Objective.J p 0 D) := by
  have ht : gap z x ≤ (∑' i, |z i|) + ∑' i, |x i| := by
    rw [← hz.1.abs.tsum_add hx.1.abs]
    exact (hz.1.sub hx.1).abs.tsum_le_tsum (fun i => abs_sub _ _) (hz.1.abs.add hx.1.abs)
  exact (weight_bound h.hats hz hx).trans (by linarith only [norm_bound h hD hx,norm_bound h hD hz,he,ht])

theorem modulus (h : Regular p) (hD : 0 ≤ D) (hx : Infimum.full x)
    (he : Objective.J p x D = opt p D) {a : ℝ} (ha : 0 < a) :
    ∃ d > 0, ∀ z : Path, Infimum.full z → Objective.J p z D < opt p D + d →
      gap (beta p z) (beta p x) < a := by
  by_contra! bad
  obtain ⟨u,_,hu,ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose Z hf hc hg using fun n => bad (u n) (hu n)
  have tt := ht.const_add (opt p D)
  rw [add_zero] at tt
  have t : Tendsto (fun n => Objective.J p (Z n) D) atTop (𝓝 (opt p D)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tt
      (Eventually.of_forall fun n => UniCell.lower h hD (hf n))
      (Eventually.of_forall fun n => (hc n).le)
  exact (not_le.mpr ha) (ge_of_tendsto (taps h hD hf t hx he) (Eventually.of_forall hg))

theorem support (h : Regular p) (hD : 0 ≤ D) (hx : Infimum.full x)
    (he : Objective.J p x D = opt p D) {a : ℝ} (ha : 0 < a) :
    ∃ r > 0, ∀ y : Hist, ‖y‖ < r → ∀ z : Path, Infimum.full z →
      opt p D + Worst.estimate (beta p x) y - a*‖y‖ ≤
        Objective.J p z D + Worst.estimate (beta p z) y := by
  obtain ⟨d,hd,hu⟩ := modulus h hD hx he ha
  let M := |32*(opt p D+Objective.J p 0 D)|
  have hm : 0 ≤ M := abs_nonneg _
  refine ⟨min (1/32) (d/(2*(M+1))),by positivity,?_⟩
  intro y hy z hz
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hy
  have ht := (abs_le.mp (pairing (Link.taps hz.1 h.hats) (Link.taps hx.1 h.hats) y)).1
  have hn := norm_nonneg y
  have hl : opt p D ≤ Objective.J p z D := UniCell.lower h hD hz
  rcases lt_or_ge (Objective.J p z D) (opt p D + d) with hg|hg
  · linarith only [hl,ht,mul_le_mul_of_nonneg_right (hu z hz hg).le hn]
  · have hu' := (lt_div_iff₀ (by positivity : 0 < 2*(M+1))).mp h2
    have hv := growth h hD hx he hz
    have hw : 32*(opt p D+Objective.J p 0 D) ≤ M := le_abs_self _
    have h₀ := mul_le_mul_of_nonneg_right h1.le (sub_nonneg.mpr hl)
    linarith only [hg,ht,hu',hn,h₀,mul_le_mul_of_nonneg_right hv hn,
      mul_le_mul_of_nonneg_right hw hn,mul_nonneg ha.le hn]

#print axioms size
#print axioms applied
#print axioms pairing
#print axioms norm_bound
#print axioms growth
#print axioms modulus
#print axioms support
end
end Periodic.Observation
