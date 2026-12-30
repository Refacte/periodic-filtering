import ObsTail
import ShiftLimit
import ShiftFinite
import UniPrice

namespace Periodic.Frechet
noncomputable section
open Grid KernelLimit Filter Observation ObsTail
open scoped Topology
set_option maxHeartbeats 1800000
variable {p : ℝ → ℝ} {x : Path} {A a r ε : ℝ} {R : Path → ℝ}
variable {ι : Type*} {s : Finset ι} {b l : ι → ℝ}

theorem oneSide (h : Regular p) (hp : Anchor.Normal p) (hA : 0 ≤ A)
    (hr : Reversal.valid p A R (A+opt p (2*A)+ε))
    {y : Hist} (hy : ‖y‖ ≤ 1/32)
    (hs : ∀ z : Path, Infimum.full z →
      opt p (2*A) + Worst.estimate (beta p x) y - a*‖y‖ ≤
      Objective.J p z (2*A) + Worst.estimate (beta p z) y) :
    Worst.estimate (beta p x) y - a*‖y‖ - ε ≤ R y := by
  by_contra! hv
  obtain ⟨c,hc,hv'⟩ := exists_between (show R y + opt p (2*A) + ε <
    opt p (2*A) + Worst.estimate (beta p x) y - a*‖y‖ by linarith)
  have hv'' := sub_pos.mpr hv'
  have gg : A + c - (A+opt p (2*A)+ε) ≤ R y := by
    apply ShiftLimit.lower hp hr
    filter_upwards [eventually_ge_atTop 1,(ObsTail.small h (2*A) y).eventually
      (gt_mem_nhds hv'')] with N hn hu
    have hD : 0 ≤ 2*A := by positivity
    obtain ⟨z,f,hz,hf,hl,ht,eq⟩ := ShiftFinite.strong (y:=⇑y) hn h.cont
      (fun t _ => h.pos t) hD (fun i => (size y i).trans hy)
    refine ⟨f,hf,hl,ht,?_⟩
    rw [eq]
    change c ≤ Frame.J (Physical.cells p) N (2*A) z + arc p N z y
    have hb := hs z ⟨Exhaustion.finite hz,hz.1⟩
    cases N with
    | zero => omega
    | succ n =>
      change remainder p (2*A) y (n+1) < _ at hu
      linarith only [hb,pad h hD hz y,hu]
  linarith only [hc,gg]

theorem uniform (h : Regular p) (hp : Anchor.Normal p) (hA : 0 ≤ A)
    (ha : 0 < a) :
    ∃ r > 0, ∀ (R : Path → ℝ) (ε : ℝ),
    Reversal.valid p A R (A+opt p (2*A)+ε) →
    ∀ y : Hist, ‖y‖ < r →
    |R y-Worst.estimate (UniPrice.taps h (2*A)) y| ≤ a*‖y‖ + ε := by
  have hD : 0 ≤ 2*A := by positivity
  obtain ⟨d,hd,hu⟩ := support h hD (UniPrice.full h _) (UniPrice.wins h hD) ha
  refine ⟨min (1/32) d,by positivity,?_⟩
  intro R ε hr y hy
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hy
  have ht := oneSide h hp hA hr h1.le (hu y h2)
  have hb := oneSide h hp hA (reflected hr) (y:=-y) (by rw [norm_neg]; exact h1.le) (hu (-y) (by rwa [norm_neg]))
  have e : Worst.estimate (UniPrice.taps h (2*A)) (-y) =
      -Worst.estimate (UniPrice.taps h (2*A)) y := by
    simp only [Worst.estimate,Pi.neg_apply,mul_neg,tsum_neg]
  change Worst.estimate (UniPrice.taps h (2*A)) (-y) - a*‖-y‖ - ε ≤ -R (-⇑(-y)) at hb
  rw [e,norm_neg,show -(⇑(-y) : Path) = ⇑y by ext; simp] at hb
  rw [abs_le]
  constructor <;> linarith! only [ht,hb]

theorem derivative (h : Regular p) (hp : Anchor.Normal p) (hA : 0 ≤ A)
    (hr : Reversal.valid p A R (A+opt p (2*A))) :
    R 0 = 0 ∧ HasFDerivAt (fun y : Hist => R y)
      (tapMap (UniPrice.taps h (2*A)) (Link.taps (UniPrice.full h _).1 h.hats)) 0 := by
  have hR : Reversal.valid p A R (A+opt p (2*A)+0) := by simpa using hr
  obtain ⟨d,hd,hu⟩ := uniform h hp hA (show 0 < (1:ℝ) by norm_num)
  have h₀ := hu R 0 hR 0 (by simpa)
  have hzero : R 0 = 0 := by
    simpa [Worst.estimate] using h₀
  refine ⟨hzero,hasFDerivAt_iff_isLittleO_nhds_zero.mpr (Asymptotics.IsLittleO.of_bound ?_)⟩
  intro a ha
  obtain ⟨r,hr',u⟩ := uniform h hp hA ha
  refine Metric.eventually_nhds_iff.mpr ⟨r,hr',?_⟩
  intro y hy
  rw [dist_zero_right] at hy
  change ‖R (⇑((0:Hist)+y)) - R 0 - Worst.estimate (UniPrice.taps h (2*A)) y‖ ≤ a * ‖y‖
  rw [zero_add,hzero,sub_zero,Real.norm_eq_abs]
  simpa using u R 0 hR y hy

theorem bank (ha : ∀ i ∈ s, 0 ≤ b i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, b i/l i) = 1) (hA : 0 ≤ A)
    (hr : Reversal.valid (Hat.profile s b l) A R
      (A+Horizon.value (Hat.profile s b l) (2*A))) :
    let h := KernelLimit.bank ha hl hn
    R 0 = 0 ∧ HasFDerivAt (fun y : Hist => R y)
      (tapMap (UniPrice.taps h (2*A)) (Link.taps (UniPrice.full h _).1 h.hats)) 0 := by
  rw [RecordLimit.identify ha hl hn (show 0 ≤ 2*A by positivity)] at hr
  exact derivative (KernelLimit.bank ha hl hn) (Anchor.bank ha hl hn) hA hr

#print axioms oneSide
#print axioms uniform
#print axioms derivative
#print axioms bank
end
end Periodic.Frechet
