import Local
import Moments

open Finset
namespace Periodic.Grid
noncomputable section

abbrev Path := ℕ → ℝ

def rest (f : Path) (m : ℕ) := ∑' i, f (i+m)
def join (m : ℕ) (x y : Path) : Path := fun j => if j < m then x j else y j

theorem shift {f : Path} (h : Summable f) (m : ℕ) :
    Summable (fun i => f (i+m)) := (summable_nat_add_iff m).mpr h

theorem part {f : Path} (h : Summable f) (m : ℕ) :
    ∑ i ∈ range m, f i + rest f m = ∑' i, f i := h.sum_add_tsum_nat_add m

theorem next {f : Path} (h : Summable f) (m : ℕ) :
    rest f m = f m + rest f (m+1) := by
  unfold rest
  rw [(shift h m).tsum_eq_zero_add, Nat.zero_add]
  simp only [show ∀ i, i + 1 + m = i + (m+1) from fun i => by omega]

theorem rest_nonneg {f : Path} (hf : ∀ i, 0 ≤ f i) (m : ℕ) : 0 ≤ rest f m :=
  tsum_nonneg fun _ => hf _

theorem drop {f : Path} (h : Summable f) (hf : ∀ i, 0 ≤ f i) {m n : ℕ} (hm : m ≤ n) :
    rest f n ≤ rest f m := by
  induction n,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact le_trans (by linarith [next h n, hf n] : rest f (n+1) ≤ rest f n) ih

theorem summable_join {x y : Path} (hx : Summable x) (hy : Summable y) (m : ℕ) :
    Summable (join m x y) := by
  apply Summable.of_norm_bounded (hx.abs.add hy.abs)
  intro j
  simp only [join,Real.norm_eq_abs]
  split
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

theorem slice {f g : Path} (hf : Summable f) (hg : Summable g) (m : ℕ)
    (eq : ∀ i < m, f i = g i) :
    (∑' i, f i) - (∑' i, g i) = rest f m - rest g m := by
  rw [← part hf m,← part hg m,Finset.sum_congr rfl
    (fun i hi => eq i (mem_range.mp hi)),add_sub_add_left_eq_sub]

theorem splice {f g h : Path} (hf : Summable f) (hg : Summable g)
    (m l : ℕ) (hm : l ≤ m) (left : ∀ i < m, f i = g i) (right : ∀ i ≥ m, f i = h i) :
    rest f l = rest g l - rest g m + rest h m := by
  have equ := slice hf hg m left
  have eqv := slice hf hg l (fun i hi => left i (by omega))
  have et : rest f m = rest h m := tsum_congr fun i => right _ (by omega)
  linarith

/-- A row is a cell integral and the tap at its left endpoint.
The price is a linear supporting coefficient. -/
structure Data where
  density : Path
  hats : Path
  price : Path
  width : ℝ
  cell : ℕ → ℝ → ℝ → ℝ
  nonneg : ∀ j, 0 ≤ density j
  decay : Summable density
  bounded : ∃ B : ℝ, ∀ j, |price j| ≤ B
  origin : price 0 = 0

def ideal (d : Data) (j : ℕ) := 3/32 * d.density j
def deviation (d : Data) (x : Path) (j : ℕ) := x j - ideal d j
def z (d : Data) (x : Path) (j : ℕ) := Local.phi (d.density j) (deviation d x j)
def line (d : Data) (x : Path) (j : ℕ) := d.price j * deviation d x j
def penalty (d : Data) (x : Path) (j : ℕ) :=
  d.width * Risk.loss (Moments.weights d.hats x j)
def row (d : Data) (x : Path) (j : ℕ) := d.cell j (x j) (x (j+1)) + penalty d x j
def red (d : Data) (x : Path) (j : ℕ) := row d x j - line d x j + line d x (j+1)
def cost (d : Data) (x : Path) := ∑' j, row d x j
def Z (d : Data) (x : Path) (m : ℕ) := rest (z d x) m

theorem sum_ideal (d : Data) : Summable (ideal d) := d.decay.mul_left _
theorem zpos (d : Data) (x : Path) (j : ℕ) : 0 ≤ z d x j :=
  Local.phi_pos (d.nonneg j) _
theorem sum_z (d : Data) {x : Path} (hx : Summable x) : Summable (z d x) :=
  Summable.of_nonneg_of_le (zpos d x) (fun _ => Local.phi_abs _ _)
    (hx.sub (sum_ideal d)).abs
theorem sum_line (d : Data) {x : Path} (hx : Summable x) : Summable (line d x) := by
  obtain ⟨B,hB⟩ := d.bounded
  apply Summable.of_norm_bounded ((hx.sub (sum_ideal d)).abs.mul_left B)
  intro j
  rw [Real.norm_eq_abs,line,abs_mul]
  exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)
theorem sum_red (d : Data) {x : Path} (hx : Summable x) (hr : Summable (row d x)) :
    Summable (red d x) := (hr.sub (sum_line d hx)).add (shift (sum_line d hx) 1)

theorem telescope (d : Data) {x : Path} (hx : Summable x) (hr : Summable (row d x)) :
    ∑' j, red d x j = cost d x := by
  have hs := sum_line d hx
  have hs' : Summable (fun i => row d x i - line d x i) := hr.sub hs
  have hzero : line d x 0 = 0 := by simp [line,d.origin]
  have he := hs.tsum_eq_zero_add
  rw [hzero,zero_add] at he
  unfold red cost
  rw [hs'.tsum_add (shift hs 1),hr.tsum_sub hs,← he,sub_add_cancel]

theorem red_congr (d : Data) {x y : Path} {j : ℕ}
    (a : x (j-1) = y (j-1)) (b : x j = y j) (c : x (j+1) = y (j+1)) :
    red d x j = red d y j := by
  simp only [red,row,line,deviation,penalty,Moments.weights,a,b,c]

theorem same_tail (d : Data) {x y : Path} (m : ℕ) (he : ∀ j < m+2, x j = y j)
    (hx : Summable x) (hy : Summable y)
    (hr : Summable (row d x)) (ht : Summable (row d y)) :
    cost d x - cost d y = rest (red d x) (m+1) - rest (red d y) (m+1) := by
  rw [← telescope d hx hr,← telescope d hy ht]
  exact slice (sum_red d hx hr) (sum_red d hy ht) (m+1)
    (fun j hj => red_congr d (he _ (by omega)) (he _ (by omega)) (he _ (by omega)))

theorem split_z (d : Data) {x y : Path} (hx : Summable x) (hy : Summable y) (m : ℕ) :
    Z d (join (m+2) x y) m = Z d x m - Z d x (m+2) + Z d y (m+2) := by
  refine splice (sum_z d (summable_join hx hy _)) (sum_z d hx) (m+2) m (by omega) ?_ ?_
  · intro j hj
    simp [z,deviation,join,hj]
  · intro j hj
    simp [z,deviation,join,not_lt.mpr hj]

theorem ideal_zero (d : Data) (m : ℕ) : Z d (ideal d) m = 0 := by
  have h : z d (ideal d) = fun _ => 0 := by
    funext i
    exact le_antisymm (le_trans (Local.phi_abs _ _) (by simp [deviation])) (zpos _ _ _)
  simp [Z,h,rest]

#print axioms shift
#print axioms part
#print axioms next
#print axioms rest_nonneg
#print axioms drop
#print axioms summable_join
#print axioms slice
#print axioms splice
#print axioms sum_ideal
#print axioms zpos
#print axioms sum_z
#print axioms sum_line
#print axioms sum_red
#print axioms telescope
#print axioms red_congr
#print axioms same_tail
#print axioms split_z
#print axioms ideal_zero
end
end Periodic.Grid

