import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory
namespace Periodic.Risk
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable {ι : Type*}

def loss (x : ℝ) := max (-x) 0
def penalty (b : ι → ℝ) := ∑' i, loss (b i)

theorem loss_bounds (x : ℝ) : 0 ≤ loss x ∧ loss x ≤ |x| := by
  exact ⟨le_max_right _ _,max_le (neg_le_abs _) (abs_nonneg _)⟩

theorem mass (x : ℝ) : |x| = x + 2 * loss x := by
  unfold loss
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [abs_of_nonneg h,max_eq_right (neg_nonpos.mpr h)]
    ring

theorem summable_loss {b : ι → ℝ} (hb : Summable b) :
    Summable (fun i => loss (b i)) :=
  Summable.of_nonneg_of_le (fun _ => (loss_bounds _).1) (fun _ => (loss_bounds _).2) hb.abs

theorem noise_floor {b : ι → ℝ} (hb : HasSum b 1) :
    (∑' i, |b i|) = 1 + 2 * penalty b := by
  simp_rw [mass]
  rw [hb.summable.tsum_add ((summable_loss hb.summable).mul_left 2), hb.tsum_eq,
    tsum_mul_left,penalty]

theorem sub_loss (x y : ℝ) : loss (x+y) ≤ loss x + loss y := by
  apply max_le
  · linarith [show -x ≤ loss x from le_max_left _ _,show -y ≤ loss y from le_max_left _ _]
  · exact add_nonneg (loss_bounds _).1 (loss_bounds _).1

theorem assembly {a b : ι → ℝ} (ha : Summable a) (hb : Summable b) :
    penalty (fun i => a i + b i) ≤ penalty a + penalty b := by
  unfold penalty
  rw [← (summable_loss ha).tsum_add (summable_loss hb)]
  exact (summable_loss (ha.add hb)).tsum_le_tsum (fun i => sub_loss _ _)
    ((summable_loss ha).add (summable_loss hb))

def reachable (μ : Measure X) (K : X → ℝ) (b : ι → ℝ) (A : ℝ) : Set ℝ :=
  {r | ∃ (g : X → ℝ) (e : ι → ℝ), (∀ x, |g x| ≤ 1) ∧
     Integrable (fun x => K x * g x) μ ∧ (∀ i, |e i| ≤ A) ∧
     r = |(∫ x, K x * g x ∂μ) - ∑' i, b i * e i|}

def signChoice (x : ℝ) := if 0 ≤ x then (1 : ℝ) else -1

theorem sign_unit (x : ℝ) : |signChoice x| = 1 := by
  unfold signChoice
  split <;> simp

theorem sign_value (x : ℝ) : x * signChoice x = |x| := by
  unfold signChoice
  split
  · rename_i h; rw [mul_one, abs_of_nonneg h]
  · rename_i h; rw [abs_of_neg (lt_of_not_ge h), mul_neg, mul_one]

theorem error_upper {b e : ι → ℝ} {A : ℝ} (hb : Summable b) (he : ∀ i, |e i| ≤ A) :
    |∑' i, b i * e i| ≤ A * ∑' i, |b i| := by
  have bound (i : ι) : ‖b i * e i‖ ≤ A * |b i| := by
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (he i) (abs_nonneg _)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) bound (hb.abs.mul_left A)
  rw [← Real.norm_eq_abs,← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum bound (hb.abs.mul_left A))

theorem peano_risk {K : X → ℝ} {b : ι → ℝ} {A : ℝ}
    (hK : Integrable K μ) (hb : HasSum b 1) (hA : 0 ≤ A) :
    IsGreatest (reachable μ K b A)
      (A + ((∫ x, |K x| ∂μ) + 2*A*penalty b)) := by
  have normed : A + ((∫ x, |K x| ∂μ) + 2*A*penalty b) =
      (∫ x, |K x| ∂μ) + A * ∑' i, |b i| := by rw [noise_floor hb]; ring
  rw [normed]
  constructor
  · refine ⟨fun x => signChoice (K x), fun i => -A * signChoice (b i),
      fun _ => (sign_unit _).le, ?_, ?_, ?_⟩
    · simp_rw [sign_value]
      exact hK.abs
    · intro i
      rw [abs_mul,abs_neg,sign_unit,mul_one,abs_of_nonneg hA]
    · have he (i : ι) : b i * (-A * signChoice (b i)) = -A * |b i| := by
        rw [← sign_value (b i)]; ring
      simp_rw [sign_value,he]
      rw [tsum_mul_left,neg_mul,sub_neg_eq_add,abs_of_nonneg]
      exact add_nonneg (integral_nonneg (fun _ => abs_nonneg _))
        (mul_nonneg hA (tsum_nonneg (fun _ => abs_nonneg _)))
  · rintro _ ⟨g,e,hg,hkg,he,rfl⟩
    apply (abs_sub _ _).trans
    refine add_le_add ?_ (error_upper hb.summable he)
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono hkg.norm hK.abs
    intro x
    change ‖K x * g x‖ ≤ |K x|
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg x)

#print axioms loss_bounds
#print axioms mass
#print axioms summable_loss
#print axioms noise_floor
#print axioms sub_loss
#print axioms assembly
#print axioms sign_unit
#print axioms sign_value
#print axioms error_upper
#print axioms peano_risk
end
end Periodic.Risk
