import AlternatingRoot
import ProfileUnique
import ProfileOrder
namespace Periodic.ProfileFaces
noncomputable section
open Set ProfileCell ProfileUnique AlternatingRoot
set_option maxHeartbeats 2000000

/-- The unknown in coordinate zero of the box is U. The actual first
cell ordinate is start U. -/
def ordinate (n : ℕ) (t : ℝ) := if n = 0 then start t else t
def F (t y : ℝ) := a (start t) y + boundary t
def G (n : ℕ) (x t y : ℝ) := b (ordinate n x) t + a t y
def row := AlternatingRoot.eq F G

theorem continuous (x : ℕ → ℝ) (n : ℕ) : Continuous (row x n) := by
  cases n with
  | zero =>
    have hs : Continuous start := by unfold start root; fun_prop
    have hb : Continuous boundary := by unfold boundary root; fun_prop
    exact (ProfileOrder.continuous_a hs continuous_const).add hb
  | succ n =>
    exact (ProfileOrder.continuous_b continuous_const continuous_id').add
      (ProfileOrder.continuous_a continuous_id' continuous_const)

theorem increasing {x y : ℕ → ℝ} (hx : 0 ≤ x 0) (h : x ≤ y) (n : ℕ) (t : ℝ) :
    row x n t ≤ row y n t := by
  cases n with
  | zero => exact add_le_add (ProfileOrder.mono le_rfl (h 1)).1 le_rfl
  | succ n =>
    have he : ordinate n (x n) ≤ ordinate n (y n) := by
      unfold ordinate
      split
      · rename_i hz
        subst n
        rcases (h 0).eq_or_lt with hl|hl
        · rw [hl]
        · exact (start_mono hx hl).le
      · exact h n
    exact add_le_add (ProfileOrder.mono he le_rfl).2 (ProfileOrder.mono le_rfl (h (n+2))).1

structure Faces (L H : ℕ → ℝ) : Prop where
  box : L ≤ H
  low : 0 < L 0
  high : H 0 < 0.05
  first : start (H 0) < 1/4
  other : ∀ n, 0 < L (n+1) ∧ H (n+1) < 1/4
  lower : ∀ n, row H n (L n) ≤ 0
  upper : ∀ n, 0 ≤ row L n (H n)

theorem existence {L H : ℕ → ℝ} (h : Faces L H) :
    ∃ u x, Solution u x ∧ u ∈ Icc (L 0) (H 0) ∧
      (∀ n, x (n+1) ∈ Icc (L (n+1)) (H (n+1))) ∧
      ∀ n, x n ∈ Ioo (0:ℝ) (1/4) := by
  have hf (x : ℕ → ℝ) (hx : ∀ n, x n ∈ Icc (L n) (H n)) (n : ℕ) :
      row x n (L n) ≤ 0 ∧ 0 ≤ row x n (H n) :=
    ⟨(increasing (h.low.le.trans (hx 0).1) (show x ≤ H from fun i => (hx i).2)
        n (L n)).trans (h.lower n),
      (h.upper n).trans (increasing h.low.le (show L ≤ x from fun i => (hx i).1) n (H n))⟩
  obtain ⟨z,hz,he⟩ := solve L H F G h.box continuous hf
    (fun _ _ hx _ hxy n t _ => increasing (h.low.le.trans (hx 0).1) hxy n t)
  let x : ℕ → ℝ := fun n => ordinate n (z n)
  have h0 : x 0 = start (z 0) := rfl
  have h1 (n : ℕ) : x (n+1) = z (n+1) := by simp [x,ordinate]
  have hu := h.low.trans_le (hz 0).1
  have small (n : ℕ) : x n ∈ Ioo (0:ℝ) (1/4) := by
    cases n with
    | zero =>
      rw [h0]
      constructor
      · exact mul_pos (by linarith) (Real.sqrt_pos_of_pos (by nlinarith))
      · rcases (hz 0).2.eq_or_lt with h'|h'
        · rw [h'];exact h.first
        · exact (start_mono hu.le h').trans h.first
    | succ n =>
      rw [h1]
      exact ⟨(h.other n).1.trans_le (hz _).1, (hz _).2.trans_lt (h.other n).2⟩
  refine ⟨z 0,x,⟨⟨hu,(hz 0).2.trans_lt h.high⟩,h0,?_,?_,?_⟩,hz 0,?_,small⟩
  · rw [h0,h1]
    exact he 0
  · intro n
    rw [h1,h1]
    exact he (n+1)
  · exact ⟨1/4,fun n => (abs_of_pos (small n).1).trans_le (small n).2.le⟩
  · intro n
    rw [h1]
    exact hz _

theorem unique {L H : ℕ → ℝ} (h : Faces L H) :
    ∃! q : ℝ × (ℕ → ℝ), Solution q.1 q.2 := by
  obtain ⟨u,x,hx,_,_,hs⟩ := existence h
  refine ⟨(u,x),hx,?_⟩
  rintro ⟨v,y⟩ hy
  obtain ⟨e,g⟩ := ProfileUnique.unique hx hy hs
  exact Prod.ext e.symm g.symm

#print axioms continuous
#print axioms increasing
#print axioms existence
#print axioms unique
end
end Periodic.ProfileFaces
