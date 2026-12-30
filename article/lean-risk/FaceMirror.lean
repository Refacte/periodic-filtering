import FaceFill
namespace Periodic.FaceMirror
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

open FaceFill
variable {I : Finset ℕ} {c : ℕ → Bool}
theorem right (hp : KernelLimit.Regular p) {i : ℕ}
    (h : i ∉ I) (a : ∀ i ∈ I, 0 < i ∧ i-1 ∉ I ∧ i+1 ∉ I)
    (e : colored I c i) (b : x i = y i) (g : ∀ j, c j ≠ c i → x j ≤ y j) :
    fill p I x (i+1) ≤ fill p I y (i+1) ∧
    depth p I (fill p I x) (i+1) ≤ depth p I (fill p I y) (i+1) := by
  have k := e.2
  by_cases t : i+1 ∈ I
  · rw [if_pos t] at k
    have u := a _ t
    have w : x (i+1+1) ≤ y (i+1+1) := g (i+2) k
    have d : fill p I x (i+1) ≤ fill p I y (i+1) := by
      simp only [fill,if_pos t,Nat.add_sub_cancel]
      linarith only [w,b]
    refine ⟨d,?_⟩
    simp only [depth,if_pos t]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine FaceOrder.mono_row hp _ u.1 ?_ d ?_
    · rw [Nat.add_sub_cancel,free h,free h,b]
    · rw [free u.2.2,free u.2.2]
      exact w
  · rw [if_neg t] at k
    simp only [free t,depth,if_neg t,le_refl,and_true]
    exact g _ k

theorem order (hp : KernelLimit.Regular p) {i : ℕ} (hi : 0 < i)
    (h : i ∉ I) (a : ∀ i ∈ I, 0 < i ∧ i-1 ∉ I ∧ i+1 ∉ I)
    (e : colored I c i) (b : x i = y i) (g : ∀ j, c j ≠ c i → x j ≤ y j) :
    reduced p I (fill p I x) i ≤ reduced p I (fill p I y) i := by
  have u := FaceFill.left hp hi h a e b g
  have v := right hp h a e b g
  have w : fill p I x i ≤ fill p I y i := by rw [free h,free h,b]
  exact add_le_add (add_le_add (FaceOrder.mono_row hp i hi u.1 w v.1) u.2) v.2

#print axioms right
#print axioms order
end
end Periodic.FaceMirror
