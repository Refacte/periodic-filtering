import DividedWeights
import DividedSize
namespace Periodic.DividedSolve
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedKernel Periodic.DividedIteration
open Periodic.DividedSize Periodic.DividedWeights

def Q (m : ℕ) (A : Index → ℝ) := sweep wt (box m) K A m m
def T (m : ℕ) (q : Index → ℝ) := transform (box m) K q
def D (m : ℕ) (A : Index → ℝ) (b : Index) := A b - T m (Q m A) b - Q m A b

theorem equation (m : ℕ) (A : Index → ℝ) (b : Index) :
    Q m A b = if wt b < m then A b - T m (Q m A) b else 0 := by
  exact congrFun (fixed wt (box m) K A m (fun a _ => triangular a)).symm b

theorem uniqueness (m : ℕ) (A q : Index → ℝ)
    (h : ∀ b, q b = if wt b < m then A b - T m q b else 0) :
    q = Q m A := by
  apply unique wt (box m) K A m (fun a _ => triangular a)
  exact funext (fun b => (h b).symm)

theorem support (m : ℕ) (A : Index → ℝ) (b : Index) (hb : wt b < m) :
    D m A b = 0 := by
  unfold D
  exact sub_eq_zero.mpr ((equation m A b).trans (if_pos hb)).symm

theorem solve {m t : ℕ} {r : ℝ} (hr : 0 ≤ r) (hm : m*r ≤ (1:ℝ)) (ht : 2*m ≤ t)
    (A : Index → ℝ) (ha : size (box t) (rad r) A ≤ 43) :
    size (box m) (rad r) (Q m A) ≤ 172 ∧ size (box t) (rad r) (D m A) ≤ 172 := by
  have hp (a : Index) : 0 ≤ rad r a := pow_nonneg hr _
  have hT := apply_kernel (box m) (box t) (rad r) hp K positive (distortion hr hm ht) (Q m A)
  have h := (difference (box t) (rad r) hp A (T m (Q m A))).trans (add_le_add ha hT)
  have hq : size (box m) (rad r) (Q m A) ≤ size (box t) (rad r) (fun b => A b - T m (Q m A) b) := by
    apply monotone (box m) (box t) (rad r) hp
    · intro b hb
      rw [inside] at hb ⊢
      omega
    intro b hb
    exact le_of_eq (congrArg abs ((equation m A b).trans (if_pos (inside.mp hb))))
  have hd : size (box t) (rad r) (D m A) ≤ size (box t) (rad r) (fun b => A b - T m (Q m A) b) := by
    apply monotone (box t) (box t) (rad r) hp (Finset.Subset.refl _)
    intro b _
    by_cases hb : wt b < m
    · rw [support m A b hb,abs_zero]
      exact abs_nonneg _
    · have h0 := (equation m A b).trans (if_neg hb)
      simp [D,h0]
  constructor <;> linarith only [h,hq,hd]

#print axioms equation
#print axioms uniqueness
#print axioms support
#print axioms solve
end
end Periodic.DividedSolve
