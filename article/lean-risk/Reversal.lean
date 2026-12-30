import Worst
import GapTransfer

namespace Periodic.Reversal
noncomputable section
open Horizon Model Grid Set MeasureTheory
set_option maxHeartbeats 1400000
variable {p f g : ℝ → ℝ} {A d V L ε : ℝ} {R : Path → ℝ}
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

/-- Worst-case guarantee at a fixed actual noise radius. -/
def valid (p : ℝ → ℝ) (A : ℝ) (R : Path → ℝ) (V : ℝ) : Prop :=
  ∀ f, signal f → ∀ e : Path, (∀ j, |e j| ≤ A) →
    |R (fun j => f j + e j) - target p f| ≤ V

/-- Data for the high-target member of an opposite pair. -/
def low (g : ℝ → ℝ) (A : ℝ) (j : ℕ) := min (g j + 2*A) 0

theorem observations (hg : Bowl.admissible d g) (hA : 0 ≤ A) (hd : 2*A ≤ d) (j : ℕ) :
    2*A-d ≤ low g A j ∧ low g A j ≤ 0 ∧ |low g A j - (g j + A)| ≤ A := by
  obtain ⟨hu,hv⟩ := hg.2.2 j
  unfold low
  refine ⟨le_min (by linarith) (by linarith),min_le_right _ _,?_⟩
  rw [abs_le]
  rcases le_total (g j + 2*A) 0 with h|h
  · rw [min_eq_left h]
    constructor <;> linarith
  · rw [min_eq_right h]
    constructor <;> linarith

theorem apply_data (hR : valid p A R V) (hf : signal f) {y : Path}
    (hy : ∀ j, |y j - f j| ≤ A) : |R y - target p f| ≤ V := by
  have h := hR f hf (fun j => y j - f j) hy
  simpa only [add_sub_cancel] using h

theorem pair (hp : Density p) (hn : (∫ t in Ioi (0:ℝ), p t) = 1)
    (hA : 0 ≤ A) (hd : 2*A ≤ d) (hR : valid p A R V) (hg : Bowl.admissible d g) :
    2*(A + target p g - V) ≤ R (low g A) - R (-(low g A)) := by
  let f := fun t => g t + A
  have h (x : ℝ) : HasDerivAt f (deriv g x) x := (hg.1 x).hasDerivAt.add_const A
  have hl : LipschitzWith 1 (deriv f) := by
    rw [show deriv f = deriv g from funext fun x => (h x).deriv]
    exact hg.2.1
  have hdf : Differentiable ℝ f := fun x => (h x).differentiableAt
  have hl' : LipschitzWith 1 (deriv (-f)) := by
    rw [show deriv (-f) = -deriv f from funext fun x => deriv.neg];exact hl.neg
  have u : ∀ j, |low g A j - f j| ≤ A := fun j => (observations hg hA hd j).2.2
  have v : ∀ j : ℕ, |(-(low g A)) j - (-f) j| ≤ A := by
    intro j
    simp only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (f j)]
    exact u j
  have e : target p f = target p g + A := by
    unfold target f
    simp only [add_mul]
    rw [integral_add (Horizon.finite hp hg) (hp.finite.const_mul A),integral_const_mul,hn,mul_one]
  have r : target p (-f) = -target p f := by
    simp only [target,Pi.neg_apply,neg_mul,integral_neg]
  have a := (abs_le.mp (apply_data hR (restrict hdf hl) u)).1
  have b := (abs_le.mp (apply_data hR (restrict hdf.neg hl') v)).2
  linarith

/-- The same ordered pair of observations works for every rule obeying
the given error bound. For strict gaps this forces a reversal. -/
theorem universal (hp : Density p) (hn : (∫ t in Ioi (0:ℝ), p t) = 1)
    (hA : 0 ≤ A) (hd : 2*A ≤ d) (hL : L < value p d) :
    ∃ y : Path, (∀ j, 2*A-d ≤ y j ∧ y j ≤ 0) ∧
      ∀ (R : Path → ℝ) (V : ℝ), valid p A R V →
        2*(A + L - V) < R y - R (-y) := by
  obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := exists_lt_of_lt_csSup (nonempty (by linarith : 0 ≤ d) p) hL
  refine ⟨low u A,fun j => ⟨(observations hu hA hd j).1,(observations hu hA hd j).2.1⟩,?_⟩
  intro r v hr
  exact lt_of_lt_of_le (by linarith : 2*(A+L-v) < 2*(A+target p u-v))
    (pair hp hn hA hd hr hu)

/-- A one-sided order defect at radius d−2A bounds the price of
enlarging the strip. Only bounded observations are used. -/
theorem secant (hp : Density p) (hn : (∫ t in Ioi (0:ℝ), p t) = 1)
    (hA : 0 ≤ A) (hd : 2*A ≤ d) (hR : valid p A R V)
    (hL : ∀ y : Path, (∀ j, 2*A-d ≤ y j ∧ y j ≤ 0) →
      R y - R (-y) ≤ 2*(d-2*A)*L) :
    A + value p d ≤ V + (d-2*A)*L := by
  by_contra! ht
  obtain ⟨y,hy,hu⟩ := universal hp hn hA hd (by linarith : V+(d-2*A)*L-A < value p d)
  linarith [hu R V hR,hL y hy]

theorem monotone (hp : Density p) (hn : (∫ t in Ioi (0:ℝ), p t) = 1)
    (hA : 0 ≤ A) (hd : 2*A ≤ d) (hR : valid p A R V) (hm : Monotone R) :
    A + value p d ≤ V := by
  have h := secant hp hn hA hd hR (L:=0) (by
    intro y hy
    have h' : y ≤ -y := fun i => (hy i).2.trans (neg_nonneg.mpr (hy i).2)
    simpa using sub_nonpos.mpr (hm h'))
  simpa using h

theorem linear {b : Path} (hb : Summable b) (_hd : 2*A ≤ d) (y : Path)
    (hy : ∀ j, 2*A-d ≤ y j ∧ y j ≤ 0) :
    Worst.estimate b y - Worst.estimate b (-y) ≤ 2*(d-2*A)*Risk.penalty b := by
  have hu (i : ℕ) : |y i| ≤ d-2*A := by
    obtain ⟨u,v⟩ := hy i
    rw [abs_of_nonpos v]
    linarith
  have he (i : ℕ) : b i * y i ≤ (d-2*A)*Risk.loss (b i) := by
    obtain ⟨u,v⟩ := hy i
    rw [Risk.loss]
    rcases le_total (b i) 0 with h|h
    · rw [max_eq_left (neg_nonneg.mpr h)]
      linarith [mul_le_mul_of_nonpos_left u h]
    · rw [max_eq_right (neg_nonpos.mpr h),mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos h v
  have h := (Worst.noise hb hu).tsum_le_tsum he ((Risk.summable_loss hb).mul_left _)
  rw [tsum_mul_left] at h
  simp only [Worst.estimate,Pi.neg_apply,mul_neg,tsum_neg,Risk.penalty]
  linarith

/-- No affine exactness or representation by heights is required. -/
theorem negative (hp : Density p) (hn : (∫ t in Ioi (0:ℝ), p t) = 1)
    (hA : 0 ≤ A) (hd : 2*A < d) {b : Path} (hb : Summable b)
    (hR : valid p A (Worst.estimate b) (A + value p (2*A) + ε)) :
    (value p d - value p (2*A) - ε)/(d-2*A) ≤ Risk.penalty b := by
  have h := secant hp hn hA hd.le hR (linear hb hd.le)
  apply (div_le_iff₀ (sub_pos.mpr hd)).mpr
  linarith

theorem reversal (hp : Density p) (hn : (∫ t in Ioi (0:ℝ), p t) = 1)
    (hA : 0 ≤ A) (hd : 2*A ≤ d) {γ : ℝ}
    (hγ : γ < value p d - value p (2*A) - ε) :
    ∃ y : Path, (∀ j, 2*A-d ≤ y j ∧ y j ≤ 0) ∧
      ∀ R : Path → ℝ, valid p A R (A + value p (2*A) + ε) →
        2*γ < R y - R (-y) := by
  obtain ⟨y,hy,he⟩ := universal hp hn hA hd
    (show value p (2*A) + ε + γ < value p d by linarith)
  refine ⟨y,hy,?_⟩
  intro r hr
  linarith [he r _ hr]

theorem forced (hp : Density p) (hn : (∫ t in Ioi (0:ℝ), p t) = 1)
    (hA : 0 ≤ A) (hd : 2*A < d) {b : Path} (hb : Summable b)
    (hR : valid p A (Worst.estimate b) (A + value p (2*A) + ε))
    (hε : ε < value p d - value p (2*A)) : ∃ j, b j < 0 :=
  GapTransfer.witness ((div_pos (sub_pos.mpr hε) (sub_pos.mpr hd)).trans_le
    (negative hp hn hA hd hb hR))

#print axioms observations
#print axioms apply_data
#print axioms pair
#print axioms universal
#print axioms secant
#print axioms monotone
#print axioms linear
#print axioms negative
#print axioms reversal
#print axioms forced
end
end Periodic.Reversal

