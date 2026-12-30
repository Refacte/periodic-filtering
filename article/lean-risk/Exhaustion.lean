import Quartic
open Periodic.Grid Periodic.Quartic Filter Finset Topology
namespace Periodic.Exhaustion
noncomputable section
set_option maxHeartbeats 900000

/-- Cut at T=n+1. The incoming half of the terminal hat has mass l n.
Cost uses only heights 0 through n and imposes zero at T. -/
def cut (d : Data) (l x : Path) (n : ℕ) : ℝ :=
    (∑ j ∈ range n, row d x j) + d.cell n (x n) 0 +
    d.width * Risk.loss (d.hats n + 2*x n - x (n-1)) +
    d.width * Risk.loss (l n - x n)

structure Records (d : Data) (R : ℝ) where
  l : Path
  level : Path
  lower : ∀ x : Path, x 0 = 0 → ∀ n, level n ≤ cut d l x n
  attain : ∀ n, ∃ x, admits (n+1) x ∧ cut d l x n ≤ level n
  tend : Tendsto level atTop (𝓝 R)
  left : ∀ n, 0 ≤ l n ∧ l n ≤ d.hats (n+1)
  width : 0 ≤ d.width
  hats : ∀ n, 0 ≤ d.hats n
  hc : ∀ j u v, 0 ≤ d.cell j u v ∧ d.cell j u 0 ≤ d.cell j u v + |v|
  summ : ∀ x, Summable x → Summable (row d x)

variable {d : Data} {R : ℝ} {x : Path}
theorem loss_mono {a b : ℝ} (h : a ≤ b) : Risk.loss b ≤ Risk.loss a :=
  max_le_max (neg_le_neg h) le_rfl

theorem last (b y : ℝ) : Risk.loss b ≤ Risk.loss (b-y) + |y| := by
  unfold Risk.loss
  exact max_le (by linarith [neg_le_abs y,le_max_left (-(b-y)) (0:ℝ)])
    (by linarith [abs_nonneg y,le_max_right (-(b-y)) (0:ℝ)])

theorem truncate (f : Records d R) (hx : Summable x) (h0 : x 0 = 0) (n : ℕ) :
    f.level n ≤ cost d x + (1+d.width)*|x (n+1)| + d.width*|x n| := by
  have hr := f.summ x hx
  have pos (j : ℕ) : 0 ≤ row d x j :=
    add_nonneg (f.hc _ _ _).1 (mul_nonneg f.width (Risk.loss_bounds _).1)
  have h : (∑ j ∈ range n, row d x j) + row d x n ≤ cost d x := by
    unfold cost
    rw [← part hr n, Grid.next hr n]
    linarith [rest_nonneg pos (n+1)]
  have e : Risk.loss (f.l n - x n) ≤ |x n| := by
    unfold Risk.loss
    exact max_le (by linarith [(f.left n).1,le_abs_self (x n)]) (abs_nonneg _)
  apply (f.lower x h0 n).trans
  unfold cut
  have g := mul_le_mul_of_nonneg_left
    (last (d.hats n + 2*x n - x (n-1)) (x (n+1))) f.width
  unfold row penalty Moments.weights at h ⊢
  linarith only [g,h,(f.hc n (x n) (x (n+1))).2,mul_le_mul_of_nonneg_left e f.width]

theorem floor (f : Records d R) (hx : Summable x) (h0 : x 0 = 0) : R ≤ cost d x := by
  have h := hx.abs.tendsto_atTop_zero
  have r := (tendsto_const_nhds (x:=cost d x) (f:=atTop (α:=ℕ))).add
    ((h.comp (tendsto_add_atTop_nat 1)).const_mul (1+d.width))
  have t := r.add (h.const_mul d.width)
  simp only [mul_zero, add_zero] at t
  exact le_of_tendsto_of_tendsto f.tend t (Eventually.of_forall (truncate f hx h0))

theorem finite {n : ℕ} (h : admits n x) : Summable x := by
  apply (summable_nat_add_iff n).mp
  simp only [h.2 _ (Nat.le_add_left n _)]
  exact summable_zero

theorem extend (f : Records d R) {n : ℕ} (h : admits (n+1) x) :
    cost d x ≤ cut d f.l x n + rest (row d (fun _ => 0)) (n+1) := by
  have eq0 (i : ℕ) (_hi : n+1 ≤ i) :
      row d (fun _ => 0) i = d.cell i 0 0 := by
    have h' : Risk.loss (d.hats i) = 0 := max_eq_right (neg_nonpos.mpr (f.hats i))
    simp [row,penalty,Moments.weights,h']
  have tail : rest (row d x) (n+2) = rest (row d (fun _ => 0)) (n+2) := by
    apply tsum_congr
    intro i
    simp only [row,penalty,Moments.weights,h.2 _ (show n+1 ≤ i+(n+2)-1 by omega),
      h.2 _ (show n+1 ≤ i+(n+2) by omega),h.2 _ (show n+1 ≤ i+(n+2)+1 by omega)]
  have hn : row d x (n+1) ≤ d.cell (n+1) 0 0 + d.width * Risk.loss (f.l n - x n) := by
    simp only [row,penalty,Moments.weights,h.2 _ le_rfl,h.2 _ (show n+1 ≤ n+1+1 by omega),
      Nat.add_sub_cancel,mul_zero,add_zero,sub_zero]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (loss_mono (sub_le_sub (f.left n).2 le_rfl)) f.width)
  have hx := f.summ x (finite h)
  have ht := f.summ (fun _ => 0) summable_zero
  unfold cost cut
  rw [← part hx n, Grid.next hx n,Grid.next hx (n+1),tail,Grid.next ht (n+1),eq0 (n+1) le_rfl]
  have hv : row d x n = d.cell n (x n) 0 +
      d.width * Risk.loss (d.hats n + 2*x n - x (n-1)) := by
    simp only [row,penalty,Moments.weights,h.2 _ le_rfl,sub_zero]
  linarith only [hn,hv]

theorem approx (f : Records d R) (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) :
    ∃ v : Path, Summable v ∧ v 0 = 0 ∧ cost d v ≤ R + R/(k:ℝ)^4 := by
  have h : Tendsto (fun n => rest (row d (fun _ => 0)) (n+1)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add (row d (fun _ => 0))).comp (tendsto_add_atTop_nat 1)
  have z := f.tend.add h
  rw [add_zero] at z
  have t : R < R + R/(k:ℝ)^4 := by
    have : 0 < k := hk
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨n,hn⟩ := (z.eventually (gt_mem_nhds t)).exists
  obtain ⟨x,hx,hc⟩ := f.attain n
  exact ⟨x,finite hx,hx.1,(extend f hx).trans ((add_le_add hc le_rfl).trans (le_of_lt hn))⟩

#print axioms loss_mono
#print axioms last
#print axioms truncate
#print axioms floor
#print axioms finite
#print axioms extend
#print axioms approx
end
end Periodic.Exhaustion
