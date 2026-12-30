import Grid
import Mathlib.Analysis.SpecificLimits.Normed

open Periodic.Grid
namespace Periodic.Shell
noncomputable section

/-- Local analytic input. The cell and penalty estimates here are precisely
the two pointwise conclusions needed from the local comparison lemma.
The zero-extended finite record is allowed. -/
structure Bounds (d : Data) (k : ℕ) (c C E : ℝ) where
  small : 0 < c
  big : 0 < C
  width : 0 ≤ d.width
  sums : ∀ x, Summable x → Summable (row d x)
  r : Path
  positive : ∀ j, 0 ≤ r j
  finite : Summable r
  total : rest r k ≤ E
  low : ∀ (x : Path) j, k ≤ j →
    c*(z d x j + z d x (j+1)) - r j ≤
    d.cell j (x j) (x (j+1)) - d.cell j (ideal d j) (ideal d (j+1))
      - line d x j + line d x (j+1)
  high : ∀ (x : Path) j, k ≤ j →
    d.cell j (x j) (x (j+1)) - d.cell j (ideal d j) (ideal d (j+1))
      - line d x j + line d x (j+1) ≤ C*(z d x j + z d x (j+1)) + r j
  tap : ∀ (x : Path) j, k ≤ j →
    penalty d x (j+1) ≤
      C*(z d x j + z d x (j+1) + z d x (j+2)) + r j + r (j+1)

variable {d : Data} {k m : ℕ} {c C E : ℝ} {x y : Path}

theorem row_pair (b : Bounds d k c C E) (x y : Path) {j : ℕ} (hj : k ≤ j) :
    red d x (j+1) - red d y (j+1) + c*z d y (j+2) ≤
    2*C*(z d x j + z d x (j+1) + z d x (j+2)) + b.r j + 3*b.r (j+1) := by
  have h : 0 ≤ penalty d y (j+1) :=
    mul_nonneg b.width (Risk.loss_bounds _).1
  unfold red row
  linarith [b.low y (j+1) (by omega), b.high x (j+1) (by omega),b.tap x j hj,
    mul_nonneg b.small.le (zpos d y (j+1)), mul_nonneg b.big.le (zpos d x j)]

theorem total_pair (b : Bounds d k c C E) (hm : k ≤ m)
    (hx : Summable x) (hy : Summable y) (he : ∀ i < m+2, x i = y i) :
    cost d x - cost d y + c * Z d y (m+2) ≤ 6*C * Z d x m + 4*E := by
  rw [same_tail d m he hx hy (b.sums _ hx) (b.sums _ hy)]
  have fx := shift (sum_red d hx (b.sums _ hx)) (m+1)
  have fy := shift (sum_red d hy (b.sums _ hy)) (m+1)
  have sz := sum_z d hx
  have f := shift (sum_z d hy) (m+2)
  have g := shift sz m
  have g' := shift sz (m+1)
  have g'' := shift sz (m+2)
  have u := shift b.finite m
  have v := shift b.finite (m+1)
  have lhs : Summable (fun i => red d x (i+(m+1)) - red d y (i+(m+1)) +
      c*z d y (i+(m+2))) := (fx.sub fy).add (f.mul_left c)
  have rhs : Summable (fun i => 2*C*(z d x (i+m) + z d x (i+(m+1)) + z d x (i+(m+2))) +
      b.r (i+m) + 3*b.r (i+(m+1))) :=
    ((((g.add g').add g'').mul_left (2*C)).add u).add (v.mul_left 3)
  have h := lhs.tsum_le_tsum (fun i => by
    simpa only [Nat.add_assoc] using row_pair b x y (j:=i+m) (by omega)) rhs
  have ff : Summable (fun i => red d x (i+(m+1)) - red d y (i+(m+1))) := fx.sub fy
  have gg : Summable (fun i => z d x (i+m) + z d x (i+(m+1))) := g.add g'
  have gz : Summable (fun i => z d x (i+m) + z d x (i+(m+1)) + z d x (i+(m+2))) := gg.add g''
  have ga : Summable (fun i => 2*C*(z d x (i+m) + z d x (i+(m+1)) + z d x (i+(m+2)))) :=
    gz.mul_left (2*C)
  have gb : Summable (fun i => 2*C*(z d x (i+m) + z d x (i+(m+1)) + z d x (i+(m+2))) +
      b.r (i+m)) := ga.add u
  rw [ff.tsum_add (f.mul_left c),fx.tsum_sub fy,tsum_mul_left,gb.tsum_add (v.mul_left 3),
    ga.tsum_add u,tsum_mul_left,tsum_mul_left,gg.tsum_add g'',g.tsum_add g'] at h
  have h1 := mul_le_mul_of_nonneg_left (drop sz (zpos d x) (Nat.le_succ m)) b.big.le
  have h2 := mul_le_mul_of_nonneg_left (drop sz (zpos d x) (Nat.le_add_right m 2)) b.big.le
  have h3 := (drop b.finite b.positive hm).trans b.total
  have h4 := (drop b.finite b.positive (show k ≤ m+1 by omega)).trans b.total
  unfold Z rest
  unfold rest at h1 h2 h3 h4
  linarith only [h,h1,h2,h3,h4]

theorem remove_tail (b : Bounds d k c C E) (hm : k ≤ m) (hx : Summable x)
    {e : ℝ} (ho : cost d x ≤ cost d (join (m+2) x (ideal d)) + e) :
    c * Z d x (m+2) ≤ 6*C * (Z d x m - Z d x (m+2)) + (4*E+e) := by
  have h := total_pair b hm (summable_join hx (sum_ideal d) (m+2)) hx
    (fun j hj => if_pos hj)
  rw [split_z d hx (sum_ideal d),ideal_zero] at h
  linarith

def factor (c C : ℝ) := 6*C/(c+6*C)

theorem contract (b : Bounds d k c C E) (hx : Summable x) {e a : ℝ}
    (init : Z d x k ≤ a)
    (he : 0 ≤ 4*E+e)
    (opt : ∀ m, k ≤ m → m+2 ≤ 3*k →
      cost d x ≤ cost d (join (m+2) x (ideal d)) + e) :
    Z d x (3*k) ≤ factor c C ^ k * a + (4*E+e)/c := by
  have hc := b.small
  have hC := b.big
  let Z' := fun i => Z d x (k+2*i)
  have bound : Z' k ≤ factor c C ^ k * a + (4*E+e)/c := by
    refine Cap.iterate (e:=(4*E+e)/(c+6*C)) Z' (by unfold factor; positivity) ?_ ?_ k ?_
    · simpa [Z'] using init.trans (le_add_of_nonneg_right (div_nonneg he hc.le))
    · apply le_of_eq
      unfold factor
      field_simp
      ring
    · intro i hi
      have hv := remove_tail (m:=k+2*i) b (by omega) hx (opt _ (by omega) (by omega))
      simpa only [Z',factor,Nat.mul_succ,← Nat.add_assoc] using
        Cap.absorb hc (by positivity : 0 < 6*C) hv
  simpa only [Z',show k+2*k=3*k by omega] using bound

theorem eventual {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, (k:ℝ)^4 * factor c C ^ k ≤ 1 := by
  have hn : 0 ≤ factor c C := by unfold factor; positivity
  have ht : factor c C < 1 := by
    unfold factor
    exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_mul_const_pow_of_lt_one 4 hn ht).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  exact ⟨m,fun i hi => (hm i hi).le⟩

#print axioms row_pair
#print axioms total_pair
#print axioms remove_tail
#print axioms contract
#print axioms eventual
end
end Periodic.Shell

