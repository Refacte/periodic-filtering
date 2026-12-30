import Shell

open Periodic.Grid Periodic.Shell Finset
namespace Periodic.Assemble
noncomputable section

variable {p d : Data} {x o a : Path} {m k : ℕ} {c C E : ℝ}

def toll (d : Data) (x : Path) := Risk.penalty (Moments.weights d.hats x)
def trueCost (d : Data) (x : Path) (D : ℝ) := cost d x + (D-d.width)*toll d x

theorem width_shift {D : ℝ} (hd : d.width ≤ D) (hp : d.width = p.width)
    (h : ∀ j, Moments.weights p.hats x j ≤ Moments.weights d.hats a j)
    (hp' : Summable (Moments.weights p.hats x)) (ha : Summable (Moments.weights d.hats a)) :
    trueCost d a D - cost d a ≤ trueCost p x D - cost p x := by
  have ht : toll d a ≤ toll p x :=
    (Risk.summable_loss ha).tsum_le_tsum (fun j => max_le_max (neg_le_neg (h j)) le_rfl)
      (Risk.summable_loss hp')
  unfold trueCost
  rw [← hp,add_sub_cancel_left,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hd)

theorem row_join (d : Data) (x y : Path) {j m : ℕ} (hj : m < j) :
    row d (join m x y) j = row d y j := by
  simp only [row,penalty,Moments.weights,join,if_neg (show ¬j < m by omega),
    if_neg (show ¬j+1 < m by omega),if_neg (show ¬j-1 < m by omega)]

theorem anterior (b : Bounds d k c C E) (ho : Summable o) (hx : Summable x) (m : ℕ) :
    cost d x - cost d (join m o x) =
      ∑ j ∈ range (m+1), (row d x j - row d (join m o x) j) := by
  have h := b.sums x hx
  have f := b.sums _ (summable_join ho hx m)
  have s : rest (row d (join m o x)) (m+1) = rest (row d x) (m+1) :=
    tsum_congr fun i => row_join _ _ _ (by omega)
  unfold cost
  rw [← part h (m+1),← part f (m+1),s,Finset.sum_sub_distrib,add_sub_add_right_eq_sub]

/-- The tap at the cut also sees the next height. -/
theorem cut_equal (bp : Bounds p k c C E) (bd : Bounds d k c C E)
    (ho : Summable o) (hx : Summable x) (ha : Summable a)
    (hc : ∀ j ≤ m, d.cell j = p.cell j)
    (hh : ∀ j ≤ m, d.hats j = p.hats j) (hw : d.width = p.width)
    (he : ∀ j ≤ m+1, a j = x j) :
    cost d a - cost d (join m o a) = cost p x - cost p (join m o x) := by
  rw [anterior bd ho ha,anterior bp ho hx]
  refine sum_congr rfl ?_
  intro j hj
  have h : j ≤ m := by rw [mem_range] at hj; omega
  simp only [row,penalty,Moments.weights,join,hc j h,hh j h,hw,
    he (j-1) (by omega),he j (by omega),he (j+1) (by omega)]

/-- Pass an absolute tail-height error to the sum of local losses. -/
theorem transport (hx : Summable x) (ha : Summable a)
    (hw : ∀ j, p.density j ≤ d.density j)
    {f : Path} (hf : Summable (fun j => |f j|))
    (hd : ∀ j, deviation d a j = deviation p x j + f j)
    (m : ℕ) : Z d a m ≤ 4 * Z p x m + 2 * ∑' j, |f j| := by
  have hz := shift (sum_z p hx) m
  have ht := shift hf m
  have hbound : ∀ i, z d a (i+m) ≤ 4*z p x (i+m) + 2*|f (i+m)| := by
    intro i
    unfold z
    rw [hd]
    exact (Local.phi_add (d.nonneg _) _ _).trans
      (add_le_add (mul_le_mul_of_nonneg_left
        (Local.phi_antitone (p.nonneg _) (hw _) _) (by norm_num : (0:ℝ) ≤ 4)) le_rfl)
  have v := (shift (sum_z d ha) m).tsum_le_tsum hbound
    ((hz.mul_left 4).add (ht.mul_left 2))
  rw [(hz.mul_left 4).tsum_add (ht.mul_left 2),tsum_mul_left,tsum_mul_left] at v
  have w := drop hf (fun i => abs_nonneg (f i)) (Nat.zero_le m)
  unfold rest at w
  simp only [Nat.add_zero] at w
  unfold Z rest
  linarith

/-- One prefix excess pays both the true-width increment and the
comparison against any reoptimized initial segment. -/
theorem invoice {D eps base : ℝ} (bp : Bounds p k c C E) (bd : Bounds d k c C E)
    (ho : Summable o) (hx : Summable x) (ha : Summable a)
    (hc : ∀ j ≤ m, d.cell j = p.cell j)
    (hh : ∀ j ≤ m, d.hats j = p.hats j) (hw : d.width = p.width)
    (he : ∀ j ≤ m+1, a j = x j)
    (hd : d.width ≤ D) (h : ∀ j, Moments.weights p.hats x j ≤ Moments.weights d.hats a j)
    (hp' : Summable (Moments.weights p.hats x)) (ha' : Summable (Moments.weights d.hats a))
    (hmin : base ≤ cost p (join m o x))
    (hex : trueCost p x D ≤ base + eps) :
    trueCost d a D ≤ cost d (join m o a) + eps := by
  linarith only [cut_equal bp bd ho hx ha hc hh hw he, width_shift hd hw h hp' ha',hmin,hex]

theorem final_cut (bd : Bounds d k c C E) (hk : k ≤ m)
    (ho : Summable o) (ha : Summable a) :
    cost d (join (m+2) o a) - cost d o ≤ 6*C * (Z d o m + Z d a m) + 4*E := by
  have hh := total_pair bd hk (summable_join ho ha (m+2)) ho
    (fun j hj => if_pos hj)
  rw [split_z d ho ha] at hh
  have h1 : 0 ≤ Z d o (m+2) := rest_nonneg (zpos d o) _
  have h2 : Z d a (m+2) ≤ Z d a m := drop (sum_z d ha) (zpos d a) (by omega)
  linarith only [hh, mul_nonneg bd.small.le h1,mul_nonneg bd.big.le h1,
    mul_le_mul_of_nonneg_left h2 bd.big.le]

#print axioms width_shift
#print axioms row_join
#print axioms anterior
#print axioms cut_equal
#print axioms transport
#print axioms invoice
#print axioms final_cut
end
end Periodic.Assemble

