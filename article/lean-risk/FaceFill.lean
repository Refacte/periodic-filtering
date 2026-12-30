import FaceOrder
namespace Periodic.FaceFill
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

variable {I : Finset ℕ} {c : ℕ → Bool}

def fill (p : ℝ → ℝ) (I : Finset ℕ) (x : Path) : Path :=
  fun i => if i ∈ I then (x (i-1)+x (i+1)-Hat.hat p i)/2 else x i

theorem free {i : ℕ} (h : i ∉ I) : fill p I x i = x i := if_neg h

theorem mono (p : ℝ → ℝ) (I : Finset ℕ) : Monotone (fill p I) := by
  intro u v h i
  unfold fill
  split
  · linarith only [h (i-1),h (i+1)]
  exact h i

theorem cts (p : ℝ → ℝ) (I : Finset ℕ) : Continuous (fill p I) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ I
  · simp only [fill,if_pos h]
    fun_prop
  simp only [fill,if_neg h]
  exact continuous_apply i

theorem relation (a : ∀ i ∈ I, i-1 ∉ I ∧ i+1 ∉ I) (i : ℕ) (h : i ∈ I) :
    fill p I x i = (fill p I x (i-1) + fill p I x (i+1) - Hat.hat p i)/2 := by
  rw [free (a _ h).1,free (a _ h).2]
  exact if_pos h

def colored (I : Finset ℕ) (c : ℕ → Bool) (i : ℕ) :=
  (if i-1 ∈ I then c (i-2) else c (i-1)) ≠ c i ∧
  (if i+1 ∈ I then c (i+2) else c (i+1)) ≠ c i

theorem left (hp : KernelLimit.Regular p) {i : ℕ} (hi : 0 < i)
    (h : i ∉ I) (a : ∀ i ∈ I, 0 < i ∧ i-1 ∉ I ∧ i+1 ∉ I)
    (e : colored I c i) (b : x i = y i) (g : ∀ j, c j ≠ c i → x j ≤ y j) :
    fill p I x (i-1) ≤ fill p I y (i-1) ∧
    depth p I (fill p I x) (i-1) ≤ depth p I (fill p I y) (i-1) := by
  have k := e.1
  by_cases t : i-1 ∈ I
  · rw [if_pos t] at k
    have u := a _ t
    have w : x (i-1-1) ≤ y (i-1-1) := by
      rw [show i-1-1 = i-2 by omega]
      exact g (i-2) k
    have d : fill p I x (i-1) ≤ fill p I y (i-1) := by
      simp only [fill,if_pos t,Nat.sub_add_cancel hi]
      linarith only [w,b]
    refine ⟨d,?_⟩
    simp only [depth,if_pos t]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine FaceOrder.mono_row hp _ u.1 ?_ d ?_
    · rw [free u.2.1,free u.2.1]
      exact w
    · rw [Nat.sub_add_cancel hi,free h,free h,b]
  · rw [if_neg t] at k
    simp only [free t,depth,if_neg t,le_refl,and_true]
    exact g _ k

#print axioms free
#print axioms mono
#print axioms cts
#print axioms relation
#print axioms left
end
end Periodic.FaceFill
