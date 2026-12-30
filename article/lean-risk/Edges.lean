import Bank
open Periodic.Grid Periodic.Shell
namespace Periodic.Edges
noncomputable section

def center (d : Data) (j : ℕ) (x : Path) :=
   d.cell j (x j) (x (j+1)) - d.cell j (ideal d j) (ideal d (j+1))
     - line d x j + line d x (j+1)

def pair (d : Data) (j : ℕ) (x : Path) := z d x j + z d x (j+1)

structure End (d : Data) (j : ℕ) (r : ℝ) where
  m : ℝ
  nn : 0 ≤ m
  flat : d.price j = 0
  flat' : d.price (j+1) = 0
  chord : ∀ u v, (|u|+|v|)/8 - m ≤ d.cell j u v ∧ d.cell j u v ≤ |u|+|v|+m
  cost : 4*(m + d.density j + d.density (j+1)) ≤ r

variable {d : Data} {j : ℕ} {r : ℝ}
theorem terminal (e : End d j r) (x : Path) :
    pair d j x / 256 - r ≤ center d j x ∧ center d j x ≤ 257 * pair d j x + r := by
  have h (i : ℕ) : z d x i ≤ |x i| + ideal d i ∧
      |x i| ≤ z d x i + d.density i + ideal d i := by
    have h0 : 0 ≤ ideal d i := mul_nonneg (by norm_num) (d.nonneg i)
    have h1 := abs_sub (x i) (ideal d i)
    have h2 := abs_add_le (x i-ideal d i) (ideal d i)
    rw [abs_of_nonneg h0] at h1
    rw [sub_add_cancel,abs_of_nonneg h0] at h2
    have h3 := Local.phi_small (d.nonneg i) (deviation d x i)
    unfold deviation at h3
    exact ⟨(Local.phi_abs _ _).trans h1,h2.trans (add_le_add h3 le_rfl)⟩
  have hx := e.chord (x j) (x (j+1))
  have hi := e.chord (ideal d j) (ideal d (j+1))
  have hp (i : ℕ) : 0 ≤ ideal d i := mul_nonneg (by norm_num) (d.nonneg i)
  rw [abs_of_nonneg (hp _),abs_of_nonneg (hp _)] at hi
  unfold center line pair
  rw [e.flat,e.flat']
  have f := h j
  have g := h (j+1)
  unfold ideal at f g hi ⊢
  constructor <;> linarith [e.nn,e.cost,d.nonneg j,d.nonneg (j+1),zpos d x j,zpos d x (j+1),
    abs_nonneg (x j),abs_nonneg (x (j+1))]

def margin (d : Data) (j : ℕ) (r : ℝ) : Prop :=
  (d.density j ≤ 2*d.density (j+1) ∧ d.density (j+2) ≤ 2*d.density (j+1) ∧
    d.density (j+1)/2 ≤ Moments.weights d.hats (ideal d) (j+1)) ∨
  (|Moments.weights d.hats (ideal d) (j+1)|+d.density j+
    2*d.density (j+1)+d.density (j+2))/8 ≤ r

theorem charge (hw : d.width ≤ 1/8) (hm : margin d j r) (hr : 0 ≤ r) (x : Path) :
    penalty d x (j+1) ≤ 257 * (z d x j + z d x (j+1) + z d x (j+2)) + r := by
  have he : Moments.weights d.hats x (j+1) =
      Moments.weights d.hats (ideal d) (j+1) + 2 * deviation d x (j+1)
        - deviation d x j - deviation d x (j+2) := by
    unfold Moments.weights deviation
    rw [Nat.add_sub_cancel]
    ring
  unfold penalty Risk.loss
  rw [he]
  have hz : 0 ≤ z d x j + z d x (j+1) + z d x (j+2) :=
    add_nonneg (add_nonneg (zpos _ _ _) (zpos _ _ _)) (zpos _ _ _)
  rcases hm with ⟨h1,h2,h3⟩|h
  · refine (Local.tap (d.nonneg j) (d.nonneg (j+1)) (d.nonneg (j+2)) h1 h2 hw h3 _ _ _).trans ?_
    change 2*(z d x j+z d x (j+1)+z d x (j+2)) ≤ _
    linarith only [hr,hz]
  · exact (Local.edge (d.nonneg j) (d.nonneg (j+1)) (d.nonneg (j+2)) hw _ _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 257) hz) h)

#print axioms terminal
#print axioms charge
end
end Periodic.Edges

