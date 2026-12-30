import FaceRestore
import UniBalance
namespace Periodic.FaceOrder
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

theorem mono_sign {a b : ℝ} (h : a ≤ b) : sg a ≤ sg b := by
  unfold sg
  split_ifs with u v v <;> linarith

theorem mono_cell (hp : KernelLimit.Regular p) (i : ℕ)
    (hx : x i ≤ y i) (hy : x (i+1) ≤ y (i+1)) {w : ℝ → ℝ}
    (hw : Continuous w) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t) :
    (∫ t in (0:ℝ)..1, w t * sg (val p i x t)) ≤
    (∫ t in (0:ℝ)..1, w t * sg (val p i y t)) := by
  apply intervalIntegral.integral_mono_on zero_le_one
    (ShapeInt.integrable (cval hp _ _) hw _ _) (ShapeInt.integrable (cval hp _ _) hw _ _)
  intro t ht
  apply mul_le_mul_of_nonneg_left _ (hn t ht)
  apply mono_sign
  unfold val kernel
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hy ht.1]

theorem mono_row (hp : KernelLimit.Regular p) (i : ℕ) (hi : 0 < i)
    (a : x (i-1) ≤ y (i-1)) (b : x i ≤ y i) (c : x (i+1) ≤ y (i+1)) :
    FaceCell.row p x i ≤ FaceCell.row p y i := by
  apply add_le_add
  · exact mono_cell hp (i-1) a (by rwa [Nat.sub_add_cancel hi])
      continuous_id' (fun t ht => ht.1)
  exact mono_cell hp i b c (show Continuous (fun t : ℝ => 1-t) by fun_prop)
    (fun t ht => sub_nonneg.mpr ht.2)

theorem cts (hp : KernelLimit.Regular p) (i : ℕ) :
    Continuous (fun x => FaceCell.row p x i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro X hx
  exact (UniBalance.pass hp hx (i-1) continuous_id').add
    (UniBalance.pass hp hx i (show Continuous (fun t : ℝ => 1-t) by fun_prop))

theorem cts_reduced (hp : KernelLimit.Regular p) (I : Finset ℕ) (i : ℕ) :
    Continuous (fun y => reduced p I y i) := by
  have c (j : ℕ) : Continuous (fun y => depth p I y j) := by
    by_cases h : j ∈ I
    · simp only [depth,if_pos h]
      exact (cts hp j).div_const _
    simp only [depth,if_neg h]
    exact continuous_const
  exact ((cts hp i).add (c (i-1))).add (c (i+1))

#print axioms mono_sign
#print axioms mono_cell
#print axioms mono_row
#print axioms cts
#print axioms cts_reduced
end
end Periodic.FaceOrder
