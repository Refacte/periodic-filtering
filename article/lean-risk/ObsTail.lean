import Observation
import Reversal
namespace Periodic.ObsTail
noncomputable section
open Grid KernelLimit Filter Observation Quartic Finset Horizon Model
open scoped Topology
set_option maxHeartbeats 1600000
variable {p : ℝ → ℝ} {x z : Path} {D A V : ℝ} {n : ℕ} {R : Path → ℝ}

def arc (p : ℝ → ℝ) (n : ℕ) (z y : Path) :=
  ∑ i ∈ range (n+1), Frame.tap (Physical.cells p) n z i * y i

def remainder (p : ℝ → ℝ) (D : ℝ) (y : Hist) (n : ℕ) :=
  rest (row (raw p D) 0) n + rest (fun i => Hat.hat p i * y i) (n+1) + Hat.hat p n * ‖y‖

theorem small (h : Regular p) (D : ℝ) (y : Hist) :
    Tendsto (remainder p D y) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => rest (row (raw p D) 0) n) atTop (𝓝 0) :=
    tendsto_sum_nat_add _
  have hu : Tendsto (fun n => rest (fun i => Hat.hat p i*y i) (n+1)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (fun i => Hat.hat p i*y i)).comp (tendsto_add_atTop_nat 1)
  simpa only [remainder,zero_mul,add_zero] using
    (ht.add hu).add (h.hats.tendsto_atTop_zero.mul_const ‖y‖)

theorem pad (h : Regular p) (hD : 0 ≤ D) (hz : admits (n+1) z) (y : Hist) :
    Objective.J p z D + Worst.estimate (beta p z) y ≤
      Frame.J (Physical.cells p) (n+1) D z + arc p (n+1) z y + remainder p D y (n+1) := by
  let b := beta p z
  have sb := Worst.noise (Link.taps (Exhaustion.finite hz) h.hats) (size y)
  have ec := extension h hD hz
  rw [price h D (Exhaustion.finite hz),← KernelLimit.split h.cont D hz] at ec
  have eq : (∑ i ∈ range (n+1), b i*y i) =
      ∑ i ∈ range (n+1), Frame.tap (Physical.cells p) (n+1) z i * y i :=
    sum_congr rfl fun i hi => by rw [before h.cont hz.1 (mem_range.mp hi)]
  have et : rest (fun i => b i*y i) (n+2) = rest (fun i => Hat.hat p i*y i) (n+2) := by
    apply tsum_congr
    intro i
    simp [b,beta,Moments.weights,hz.2 _ (show n+1 ≤ i+(n+1) by omega),
        hz.2 _ (show n+1 ≤ i+(n+2) by omega),hz.2 _ (show n+1 ≤ i+(n+2)+1 by omega)]
  have eb : b (n+1) = Hat.hat p (n+1) - z n := by
    simp [b,beta,Moments.weights,hz.2 _ le_rfl,hz.2 _ (show n+1 ≤ n+1+1 by omega)]
  have ef : Frame.tap (Physical.cells p) (n+1) z (n+1) = incoming p n - z n := by
    simp [Frame.tap,incoming,hz.2 _ le_rfl]
  have em : b (n+1)*y (n+1) ≤ Frame.tap (Physical.cells p) (n+1) z (n+1)*y (n+1) +
      Hat.hat p (n+1)*‖y‖ := by
    rw [eb,ef]
    obtain ⟨_,hl,hu⟩ := hats h n
    linarith only [mul_le_mul_of_nonneg_left ((abs_le.mp (size y (n+1))).2) (sub_nonneg.mpr hu),
      mul_nonneg hl (norm_nonneg y)]
  have ew : Worst.estimate b y = (∑ i ∈ range (n+1), b i*y i) + rest (fun i => b i*y i) (n+1) :=
    (part sb (n+1)).symm
  rw [eq,Grid.next sb (n+1)] at ew
  change Objective.J p z D + Worst.estimate b y ≤ _
  unfold arc remainder
  rw [sum_range_succ (n:=n+1)]
  change Worst.estimate b y = _ + (b (n+1)*y (n+1) + rest (fun i => b i*y i) (n+2)) at ew
  rw [et] at ew
  linarith! only [ec,em,ew]

theorem reflected (hr : Reversal.valid p A R V) :
    Reversal.valid p A (fun y => -R (-y)) V := by
  rintro f ⟨v,hv,hl⟩ e he
  have hf : signal (-f) := ⟨-v,fun i hi => (hv i hi).neg,hl.neg⟩
  have h := hr (-f) hf (-e) (fun i => by simpa using he i)
  have h₀ : target p (-f) = -target p f := by
    simp only [target,Pi.neg_apply,neg_mul,MeasureTheory.integral_neg]
  rw [h₀, show (fun j : ℕ => (-f) j+(-e) j) = -(fun j : ℕ => f j+e j) by
    ext; simp [add_comm]] at h
  dsimp only
  rw [← abs_neg]
  simpa only [neg_sub,sub_neg_eq_add,neg_neg,add_comm] using h

#print axioms small
#print axioms pad
#print axioms reflected
end
end Periodic.ObsTail
