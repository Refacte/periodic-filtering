import Scale
import Sites
namespace Periodic.Trial
noncomputable section
open Grid Theory Bank Setup Scale
set_option maxHeartbeats 1800000

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k : ℕ} {D : ℝ}

theorem edge (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    Link.integral f 0 0 0 ≤ Link.integral f 0 0 x + |x|/2 := by
  let g := K f 0 0 x
  have hg : Continuous g := (kernel hf 0 0 x).cont
  have h : Link.integral f 0 0 0 ≤ ∫ t in (0:ℝ)..1, |g t| + Local.line 0 |x| t := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((kernel hf 0 0 0).cont.abs.intervalIntegrable _ _)
      ((hg.abs.add (Local.line_cont 0 |x|)).intervalIntegrable _ _)
    intro t ht
    have e := abs_sub (g t) (t*x)
    rw [abs_mul,abs_of_nonneg ht.1] at e
    unfold Local.line
    simp only [mul_zero,zero_add]
    change _ ≤ |g t| + t * |x|
    convert e using 2
    unfold g K
    rw [Physical.chord _ 0 x]
    ring
  rw [intervalIntegral.integral_add (hg.abs.intervalIntegrable _ _)
    ((Local.line_cont 0 |x|).intervalIntegrable _ _),Local.line_int] at h
  apply h.trans
  change Link.integral f 0 0 x + _ ≤ _
  linarith

theorem sagging (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (b : Bool) (k j : ℕ) :
    Link.integral (prof s a l b k) j 0 0 ≤ Hat.profile s a l j / 8 := by
  rw [represent _ j 0 0 0 0,sub_zero]
  refine (sag ha hl b k j).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact mul_le_of_le_one_left (positive ha _ _) (wt_range b k _).2

theorem simple (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hk : 1 ≤ k) (D : ℝ) (j : ℕ) :
    row (book ha hl true hk D) (fun _ => 0) j = Link.integral (prof s a l true k) j 0 0 := by
  have h : 0 ≤ Hat.hat (prof s a l true k) j := by
    cases j with
    | zero =>
      rw [Hat.hat,if_pos rfl]
      exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
        mul_nonneg (sub_nonneg.mpr ht.2) (nn ha _ _ _ _)
    | succ j =>
      exact ((book ha hl true hk D).nonneg (j+2)).trans (Concrete.lower ha hl true k j)
  change _ + _ * Risk.loss (Hat.hat (prof s a l true k) j + 2*0 - 0 - 0) = _
  simp only [Risk.loss,mul_zero,add_zero,sub_zero,max_eq_right (neg_nonpos.mpr h)]
  rfl

theorem trial (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hk : 1 ≤ k) (hw : 0 ≤ D) {x : Path} (hx : Summable x) (h0 : x 0 = 0) :
    cost (book ha hl true hk D) (fun _ => 0) ≤ 17 * cost (book ha hl false hk D) x := by
  let f := prof s a l false k
  let d := book ha hl false hk D
  let p := book ha hl true hk D
  let z : Path := fun _ => 0
  have hz : Summable z := summable_zero
  have H := samples s a l hl
  have hp := sums ha hl true hk D z hz
  have tail : rest (row p z) 1 ≤ total s a l / 8 := by
    rw [← H.tsum_eq,← tsum_div_const]
    exact (shift hp 1).tsum_le_tsum
      (fun i => (simple ha hl hk D (i+1)).trans_le (sagging ha hl true k (i+1)))
      (H.summable.div_const 8)
  have ht : Hat.profile s a l 1 ≤ total s a l := by
    simpa using (H.summable.le_tsum 0 (fun j _ => positive ha l _)).trans_eq H.tsum_eq
  have he : row p z 0 = Link.integral f 0 0 0 := by
    rw [show row p z 0 = _ from simple ha hl hk D 0]
    have h : f = Hat.profile s a l := by ext; simp [f,prof,w]
    rw [h,Link.early s a l hk (by omega : 0 < 4*k)]
    rfl
  have h1 : |x 1|/4 - Hat.profile s a l 1 / 8 ≤ d.cell 1 (x 1) (x 2) := by
    have h := Local.left_chord (kernel (cont s a l false k) 1 0 0).cont (x 1) (x 2)
    have h' := sagging ha hl false k 1
    change _ ≤ Link.integral (prof s a l false k) 1 (x 1) (x 2)
    rw [represent _ 1 0 0,sub_zero,sub_zero]
    rw [represent _ 1 0 0,sub_zero,Nat.cast_one] at h'
    exact (sub_le_sub_left h' _).trans h
  have rc (j : ℕ) : d.cell j (x j) (x (j+1)) ≤ row d x j := le_add_of_nonneg_right
    (mul_nonneg (le_min hw (by norm_num)) (Risk.loss_bounds _).1)
  have h2 := rc 0
  rw [h0] at h2
  have h3 : row p z 0 ≤ row d x 0 + |x 1|/2 := he.trans_le
    ((edge f (cont _ _ _ _ _) (x 1)).trans (add_le_add_left h2 _))
  have sum : row d x 0 + row d x 1 ≤ cost d x := by
    have hh := sums ha hl false hk D x hx
    have ee := hh.tsum_eq_zero_add
    change cost d x = row d x 0 + rest (row d x) 1 at ee
    rw [ee,Grid.next hh 1]
    exact add_le_add_right (le_add_of_nonneg_right
      (rest_nonneg (row_nonneg ha hl false hk hw x) _)) _
  have ep : cost p z = row p z 0 + rest (row p z) 1 := hp.tsum_eq_zero_add
  have h4 : total s a l ≤ 32 * cost d x := scale ha hl hk hw hx
  have h5 : 0 ≤ row d x 0 := row_nonneg ha hl false hk hw x 0
  have h6 : 0 ≤ row d x 1 := row_nonneg ha hl false hk hw x 1
  change cost p z ≤ 17 * cost d x
  linarith only [h1,rc 1,ht,h3,sum,h4,h5,h6,ep,tail]

#print axioms edge
#print axioms sagging
#print axioms simple
#print axioms trial
end
end Periodic.Trial
