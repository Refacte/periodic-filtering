import UniStrong
import RecordLimit
namespace Periodic.UniPrice
noncomputable section
open Grid KernelLimit Filter UniDirect Set
open scoped Topology
set_option maxHeartbeats 1800000
variable {p : ℝ → ℝ} {D d : ℝ} {x : Path}

/-- The extension to negative arguments is constant and used only for limits. -/
def heights (h : Regular p) (d : ℝ) : Path :=
  (existsUnique h (le_max_left 0 d)).exists.choose

def taps (h : Regular p) (d : ℝ) : Path := Moments.weights (Hat.hat p) (heights h d)

def charge (h : Regular p) (d : ℝ) := Risk.penalty (taps h d)

theorem full (h : Regular p) (D : ℝ) : Infimum.full (heights h D) :=
  (existsUnique h (le_max_left 0 D)).exists.choose_spec.1

theorem wins (h : Regular p) (hD : 0 ≤ D) :
    Objective.J p (heights h D) D = Objective.optimum p Infimum.full D := by
  have e : Objective.J p (heights h D) (max 0 D) = Objective.optimum p Infimum.full (max 0 D) :=
    (existsUnique h (le_max_left 0 D)).exists.choose_spec.2
  rwa [max_eq_right hD] at e

theorem nonneg (h : Regular p) (D : ℝ) : 0 ≤ charge h D :=
  tsum_nonneg fun _ => (Risk.loss_bounds _).1

theorem affine (h : Regular p) (hd : 0 ≤ d) (D : ℝ) :
    Objective.J p (heights h d) D = Objective.optimum p Infimum.full d + (D-d)*charge h d := by
  rw [← wins h hd]
  unfold Objective.J charge taps
  ring

theorem support (h : Regular p) (hD : 0 ≤ D) (hd : 0 ≤ d) :
    Objective.optimum p Infimum.full d ≤
      Objective.optimum p Infimum.full D + (d-D)*charge h D := by
  rw [← affine h hD]
  exact UniCell.lower h hd (full h D)

theorem decrease (h : Regular p) (hD : 0 ≤ D) (hd : D ≤ d) : charge h d ≤ charge h D := by
  rcases hd.eq_or_lt with e | w
  · rw [e]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr w)).mp
  linarith only [support h hD (hD.trans hd),support h (hD.trans hd) hD]

theorem excess (h : Regular p) (hD : 0 ≤ D) (d : ℝ) :
    Objective.J p (heights h d) D ≤
      Objective.optimum p Infimum.full D + |max 0 d - D| * charge h 0 := by
  have eq : heights h d = heights h (max 0 d) := by
    have hu : Objective.J p (heights h d) (max 0 d) = Objective.optimum p Infimum.full (max 0 d) :=
      (existsUnique h (le_max_left 0 d)).exists.choose_spec.2
    exact (existsUnique h (le_max_left 0 d)).unique ⟨full _ _,hu⟩ ⟨full _ _,wins _ (le_max_left _ _)⟩
  rw [eq,affine h (le_max_left 0 d)]
  have hd := le_max_left (0:ℝ) d
  have h₀ := support h hD hd
  rcases le_total D (max 0 d) with w | w
  · rw [abs_of_nonneg (sub_nonneg.mpr w)]
    linarith only [h₀,mul_le_mul_of_nonneg_left (decrease h le_rfl hD) (sub_nonneg.mpr w),
      mul_nonneg (sub_nonneg.mpr w) (nonneg h (max 0 d))]
  · rw [abs_of_nonpos (sub_nonpos.mpr w)]
    linarith only [h₀,mul_le_mul_of_nonneg_left (decrease h le_rfl hd) (sub_nonneg.mpr w),
      mul_nonneg (sub_nonneg.mpr w) (nonneg h D)]

theorem approaching (h : Regular p) (hD : 0 ≤ D) :
    Tendsto (fun d => Objective.J p (heights h d) D) (𝓝 D)
      (𝓝 (Objective.optimum p Infimum.full D)) := by
  have t := ((((tendsto_const_nhds (x:=(0:ℝ))).max
    (show Tendsto (fun a => a) (𝓝 D) (𝓝 D) from tendsto_id)).sub_const D).abs).mul_const (charge h 0)
  rw [max_eq_right hD,sub_self,abs_zero,zero_mul] at t
  have e := t.const_add (Objective.optimum p Infimum.full D)
  rw [add_zero] at e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds e
    (Eventually.of_forall fun d => UniCell.lower h hD (full h d))
    (Eventually.of_forall fun d => excess h hD d)

theorem continuous_taps (h : Regular p) (hD : 0 ≤ D) :
    Tendsto (fun d => UniStrong.gap (taps h d) (taps h D)) (𝓝 D) (𝓝 0) := by
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro u hu
  exact UniStrong.taps h hD (X:=fun n => heights h (u n)) (fun _ => full _ _)
    ((approaching h hD).comp hu) (full h D) (wins h hD)

theorem continuous_charge (h : Regular p) (hD : 0 ≤ D) : ContinuousAt (charge h) D := by
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro u hu
  exact UniStrong.loss h hD (X:=fun n => heights h (u n)) (fun _ => full _ _)
    ((approaching h hD).comp hu) (full h D) (wins h hD)

theorem secant (h : Regular p) (hD : 0 ≤ D) (hd : D < d) :
    charge h d ≤ (Objective.optimum p Infimum.full d - Objective.optimum p Infimum.full D)/(d-D) ∧
    (Objective.optimum p Infimum.full d - Objective.optimum p Infimum.full D)/(d-D) ≤ charge h D := by
  rw [le_div_iff₀ (sub_pos.mpr hd),div_le_iff₀ (sub_pos.mpr hd)]
  constructor <;> linarith only [support h hD (hD.trans hd.le),support h (hD.trans hd.le) hD]

theorem derivative (h : Regular p) (hD : 0 ≤ D) :
    HasDerivWithinAt (Objective.optimum p Infimum.full) (charge h D) (Ici 0) D := by
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_dist_tendsto_zero]
  have v := tendsto_iff_dist_tendsto_zero.mp (continuous_charge h hD).tendsto
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (v.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [Real.dist_eq,Real.dist_eq,slope_def_field]
  rcases lt_or_gt_of_ne (show d ≠ D from hd.2) with e|e
  · have u := secant h (show 0 ≤ d from hd.1) e
    rw [← neg_div_neg_eq,neg_sub,neg_sub,abs_of_nonneg (sub_nonneg.mpr u.1),
      abs_of_nonneg (sub_nonneg.mpr (decrease h hd.1 e.le))]
    linarith only [u.2]
  · have u := secant h hD e
    rw [abs_of_nonpos (sub_nonpos.mpr u.2),abs_of_nonpos (sub_nonpos.mpr (decrease h hD e.le))]
    linarith

theorem bank {ι : Type*} {s : Finset ι} {a l : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) :
    HasDerivWithinAt (Horizon.value (Hat.profile s a l))
      (Risk.penalty (taps (KernelLimit.bank ha hl hn) D)) (Ici 0) D :=
  (derivative (KernelLimit.bank ha hl hn) hD).congr
    (fun _ hd => RecordLimit.identify ha hl hn hd) (RecordLimit.identify ha hl hn hD)

#print axioms full
#print axioms wins
#print axioms nonneg
#print axioms affine
#print axioms support
#print axioms decrease
#print axioms excess
#print axioms approaching
#print axioms continuous_taps
#print axioms continuous_charge
#print axioms secant
#print axioms derivative
#print axioms bank
end
end Periodic.UniPrice
