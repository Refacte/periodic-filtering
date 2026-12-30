import FiniteDual

namespace Periodic.KernelLimit
open Grid Quartic Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1500000

variable {p : ℝ → ℝ} {D : ℝ} {n : ℕ} {x : Path}
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

/-- Data restricted to the unmodified, actual width. Only the cell,
hat and width fields occur in the cost. -/
def raw (p : ℝ → ℝ) (D : ℝ) : Data where
  density := fun _ => 0
  hats := Hat.hat p
  price := fun _ => 0
  width := D
  cell := Link.integral p
  nonneg _ := le_rfl
  decay := summable_zero
  bounded := ⟨0,fun _ => by simp⟩
  origin := rfl

def incoming (p : ℝ → ℝ) (n : ℕ) := Physical.R (Physical.cells p n)

structure Regular (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  pos : ∀ t, 0 < p t
  hats : Summable (Hat.hat p)
  cells : ∀ x : Path, Summable x →
    Summable (fun i => Link.integral p i (x i) (x (i+1)))

theorem bank (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) : Regular (Hat.profile s a l) := by
  refine ⟨Hat.profile_cont _ _ _,?_,(Hat.total_mass s a l hl).summable,?_⟩
  · intro t
    obtain ⟨i,hi,h⟩ := Certified.nontrivial_bank ha hn
    exact Finset.sum_pos' (fun j hj => mul_nonneg (ha j hj) (Real.exp_pos _).le)
      ⟨i,hi,mul_pos h (Real.exp_pos _)⟩
  · intro y hy
    rw [← Direct.all_poles s a l 1]
    let d := Theory.book ha hl false (show 1 ≤ 1 from le_rfl) 0
    have hr := Theory.sums ha hl false (show 1 ≤ 1 from le_rfl) 0 y hy
    have hb : Summable (Moments.weights d.hats y) :=
      Link.taps hy (Theory.hats_sum s a l hl false (show 1 ≤ 1 from le_rfl))
    have hh := (Risk.summable_loss hb).mul_left d.width
    exact (hr.sub hh).congr (fun j => by simp [row,penalty,d,Theory.book])

theorem rows (h : Regular p) (D : ℝ) (hx : Summable x) :
    Summable (row (raw p D) x) :=
  (h.cells x hx).add ((Risk.summable_loss (Link.taps hx h.hats)).mul_left D)

theorem price (h : Regular p) (D : ℝ) (hx : Summable x) :
    cost (raw p D) x = Objective.J p x D := by
  unfold cost row penalty Objective.J Risk.penalty
  simp only [raw]
  rw [(h.cells x hx).tsum_add ((Risk.summable_loss (Link.taps hx h.hats)).mul_left D)]
  rw [tsum_mul_left]

theorem hats (h : Regular p) (n : ℕ) :
    0 ≤ Hat.hat p n ∧ 0 ≤ incoming p n ∧ incoming p n ≤ Hat.hat p (n+1) := by
  have hl (i : ℕ) : 0 ≤ Physical.L (Physical.cells p i) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr ht.2) (h.pos _).le
  have hr (i : ℕ) : 0 ≤ Physical.R (Physical.cells p i) := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t ht
    exact mul_nonneg ht.1 (h.pos _).le
  have e (i : ℕ) : Hat.hat p i = Physical.hat (Physical.cells p) i := by
    rw [Physical.triangular h.cont];rfl
  rw [e n,e (n+1),Physical.hat]
  refine ⟨?_,hr n,le_add_of_nonneg_right (hl _)⟩
  cases n with
  | zero => exact hl 0
  | succ i => exact add_nonneg (hr i) (hl (i+1))

theorem comparison (h : Regular p) (n : ℕ) (u v : ℝ) :
    0 ≤ Link.integral p n u v ∧
      Link.integral p n u 0 ≤ Link.integral p n u v + |v| := by
  refine ⟨intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _),?_⟩
  have hc := (Theory.kernel h.cont n u v).cont
  rw [Theory.represent p n u v u 0,Theory.represent p n u v u v,sub_self,sub_self,
    zero_sub]
  simpa only [abs_zero,zero_add,add_zero,abs_neg,add_comm] using (Local.chord hc 0 (-v)).2

theorem before (hp : Continuous p) (hz : x 0 = 0) {i : ℕ} (hi : i < n) :
    Frame.tap (Physical.cells p) n x i = Moments.weights (Hat.hat p) x i := by
  rw [← (Link.agreement hp x i).1,Physical.split_tap hz,Frame.tap,if_pos hi,add_comm]
  cases i <;> simp [Physical.incoming]

/-- The entire terminal tap is charged. The density to its right is absent. -/
theorem split (hp : Continuous p) (D : ℝ) (hx : admits (n+1) x) :
    Frame.J (Physical.cells p) (n+1) D x =
      Exhaustion.cut (raw p D) (incoming p) x n := by
  have ht : Frame.tap (Physical.cells p) (n+1) x (n+1) = incoming p n - x n := by
    simp [Frame.tap,incoming,hx.2 _ le_rfl]
  have hb : Frame.tap (Physical.cells p) (n+1) x n =
      Hat.hat p n + 2*x n - x (n-1) := by
    rw [before hp hx.1 (Nat.lt_succ_self n),Moments.weights,hx.2 _ le_rfl,sub_zero]
  unfold Frame.J Frame.smooth Exhaustion.cut
  rw [sum_range_succ,sum_range_succ (n:=n+1),sum_range_succ (n:=n)
    (f:=fun i => Risk.loss (Frame.tap (Physical.cells p) (n+1) x i)),ht,hb]
  have he : (∑ i ∈ range n, row (raw p D) x i) =
      (∑ i ∈ range n, Physical.cost (Physical.cells p) x i) +
      D * ∑ i ∈ range n, Risk.loss (Frame.tap (Physical.cells p) (n+1) x i) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    rw [before hp hx.1 (lt_trans (mem_range.mp hi) (Nat.lt_succ_self n))]
    rfl
  have eq : Physical.cost (Physical.cells p) x n = Link.integral p n (x n) 0 := by
    change Link.integral p n (x n) (x (n+1)) = _
    rw [hx.2 _ le_rfl]
  rw [he,eq]
  simp only [raw]
  ring

theorem minimum (h : Regular p) (hD : 0 ≤ D) (n : ℕ) :
    ∃ y : Path, admits (n+1) y ∧
      FiniteDual.optimum p (n+1) D = Exhaustion.cut (raw p D) (incoming p) y n ∧
      ∀ z : Path, z 0 = 0 →
        FiniteDual.optimum p (n+1) D ≤ Exhaustion.cut (raw p D) (incoming p) z n := by
  obtain ⟨y,_,hy,_,_,_,_,hv⟩ := FiniteDual.strong (N:=n+1) (by omega)
    h.cont (fun t _ => h.pos t) hD
  obtain ⟨_,_,hg,_,hm⟩ := hv D (min_le_left _ _) le_rfl
  have e : FiniteDual.optimum p (n+1) D = Frame.J (Physical.cells p) (n+1) D y :=
    hg.csSup_eq
  refine ⟨y,hy,e.trans (split h.cont D hy),?_⟩
  intro z hz
  let v := Grid.join (n+1) z (fun _ => 0)
  have eq (i : ℕ) (hi : i ≤ n) : v i = z i :=
    if_pos (by omega : i < n+1)
  have ha : admits (n+1) v := ⟨(eq 0 (by omega)).trans hz,
    fun i hi => if_neg (not_lt.mpr hi)⟩
  have hs : (∑ j ∈ range n, row (raw p D) v j) = ∑ j ∈ range n, row (raw p D) z j := by
    refine sum_congr rfl ?_
    intro i hi
    have hi' := mem_range.mp hi
    simp only [row,penalty,Moments.weights,eq i (by omega),eq (i+1) (by omega),
      eq (i-1) (by omega)]
  rw [e]
  refine (hm v ha).trans_eq ?_
  rw [split h.cont D ha]
  unfold Exhaustion.cut
  rw [hs,eq n le_rfl,eq (n-1) (by omega)]

theorem positive (hD : 0 ≤ D) (p : ℝ → ℝ) (x : Path) (i : ℕ) :
    0 ≤ row (raw p D) x i :=
  add_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _))
    (mul_nonneg hD (Risk.loss_bounds _).1)

/-- The two endpoint heights suffice, including for n = 0 and arbitrary width. -/
theorem truncate (h : Regular p) (hD : 0 ≤ D) (hx : Infimum.full x) (n : ℕ) :
    FiniteDual.optimum p (n+1) D ≤
      Objective.J p x D + (1+D)*|x (n+1)| + D*|x n| := by
  obtain ⟨_,_,_,hm⟩ := minimum h hD n
  refine (hm x hx.2).trans ?_
  rw [← price h D hx.1]
  let d := raw p D
  have hr := rows h D hx.1
  have ht : (∑ j ∈ range n, row d x j) + row d x n ≤ cost d x := by
    change (∑ j ∈ range n, row (raw p D) x j) + row (raw p D) x n ≤ cost (raw p D) x
    unfold cost
    rw [← part hr n,Grid.next hr n]
    linarith [rest_nonneg (positive hD p x) (n+1)]
  have he : Risk.loss (incoming p n - x n) ≤ |x n| := by
    unfold Risk.loss
    exact max_le (by linarith [(hats h n).2.1,le_abs_self (x n)]) (abs_nonneg _)
  have hb := mul_le_mul_of_nonneg_left
    (Exhaustion.last (Hat.hat p n + 2*x n - x (n-1)) (x (n+1))) hD
  unfold Exhaustion.cut
  simp only [d,row,penalty,Moments.weights,raw] at ht ⊢
  linarith only [ht,hb,(comparison h n (x n) (x (n+1))).2,mul_le_mul_of_nonneg_left he hD]

theorem extension (h : Regular p) (hD : 0 ≤ D) (hx : admits (n+1) x) :
    cost (raw p D) x ≤ Exhaustion.cut (raw p D) (incoming p) x n +
      rest (row (raw p D) (fun _ => 0)) (n+1) := by
  let d := raw p D
  have eq0 (i : ℕ) : row d (fun _ => 0) i = d.cell i 0 0 := by
    have hz : Risk.loss (d.hats i) = 0 := max_eq_right (neg_nonpos.mpr (hats h i).1)
    simp [row,penalty,Moments.weights,hz]
  have tail : rest (row (raw p D) x) (n+2) = rest (row (raw p D) (fun _ => 0)) (n+2) := by
    apply tsum_congr
    intro i
    simp only [row,penalty,Moments.weights,hx.2 _ (show n+1 ≤ i+(n+2)-1 by omega),
      hx.2 _ (show n+1 ≤ i+(n+2) by omega),hx.2 _ (show n+1 ≤ i+(n+2)+1 by omega)]
  have hn : row d x (n+1) ≤ d.cell (n+1) 0 0 + D * Risk.loss (incoming p n - x n) := by
    simp only [row,penalty,Moments.weights,hx.2 _ le_rfl,hx.2 _ (show n+1 ≤ n+1+1 by omega),
      Nat.add_sub_cancel,mul_zero,add_zero,sub_zero]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Exhaustion.loss_mono (sub_le_sub (hats h n).2.2 le_rfl)) hD)
  have hr := rows h D (Exhaustion.finite hx)
  have ht := rows h D (x:=fun _ => 0) summable_zero
  unfold cost Exhaustion.cut
  rw [← part hr n,Grid.next hr n,Grid.next hr (n+1),tail,Grid.next ht (n+1)]
  have hv : row d x n = d.cell n (x n) 0 +
      D * Risk.loss (d.hats n + 2*x n - x (n-1)) := by
    simp only [row,penalty,Moments.weights,hx.2 _ le_rfl,sub_zero];rfl
  have e := eq0 (n+1)
  unfold d at hn hv e
  simp only [raw] at hn hv e ⊢
  linarith only [hn,hv,e]

theorem lower (h : Regular p) (hD : 0 ≤ D) (n : ℕ) :
    Objective.optimum p Infimum.full D ≤ FiniteDual.optimum p (n+1) D +
      rest (row (raw p D) (fun _ => 0)) (n+1) := by
  obtain ⟨y,hy,e,_⟩ := minimum h hD n
  have h' := Exhaustion.finite hy
  have hl : Objective.optimum p Infimum.full D ≤ Objective.J p y D := by
    unfold Objective.optimum
    refine csInf_le ?_ ⟨y,⟨h',hy.1⟩,rfl⟩
    refine ⟨0,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    rw [← price h D hz.1]
    exact tsum_nonneg (positive hD p z)
  rw [e]
  rw [← price h D h'] at hl
  exact hl.trans (extension h hD hy)

/-- This argument uses finite duality and scalar tail estimates. -/
theorem exhaustion (h : Regular p) (hD : 0 ≤ D) :
    Tendsto (fun N => FiniteDual.optimum p N D) atTop (𝓝 (Objective.optimum p Infimum.full D)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hr : Tendsto (fun n => rest (row (raw p D) (fun _ => 0)) (n+1)) atTop (𝓝 0) :=
      (tendsto_sum_nat_add (row (raw p D) (fun _ => 0))).comp (tendsto_add_atTop_nat 1)
    have ht := (tendsto_const_nhds (x:=Objective.optimum p Infimum.full D)).sub hr
    rw [sub_zero] at ht
    filter_upwards [ht.eventually (lt_mem_nhds hb)] with n hn
    exact lt_of_lt_of_le hn (sub_le_iff_le_add.mpr (lower h hD n))
  · intro b hb
    have hn : {y | ∃ z, Infimum.full z ∧ Objective.J p z D = y}.Nonempty :=
      ⟨_,fun _ => 0,⟨summable_zero,rfl⟩,rfl⟩
    obtain ⟨_,⟨z,hz,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt hn hb
    have hs := hz.1.abs.tendsto_atTop_zero
    have hr := (tendsto_const_nhds (x:=Objective.J p z D) (f:=atTop (α:=ℕ))).add
      ((hs.comp (tendsto_add_atTop_nat 1)).const_mul (1+D))
    have ht := hr.add (hs.const_mul D)
    simp only [mul_zero,add_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hlt)] with n hn'
    exact lt_of_le_of_lt (truncate h hD hz n) hn'

theorem converges (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) :
    Tendsto (fun N => FiniteDual.optimum (Hat.profile s a l) N D) atTop
      (𝓝 (Objective.optimum (Hat.profile s a l) Infimum.full D)) :=
  exhaustion (bank ha hl hn) hD

theorem clipping (h : Regular p) (hD : 0 ≤ D) :
    Objective.optimum p Infimum.full D =
      Objective.optimum p Infimum.full (min D (1/16)) := by
  apply tendsto_nhds_unique (exhaustion h hD)
  have ht := exhaustion h (le_min hD (by norm_num : (0:ℝ) ≤ 1/16))
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (FiniteDual.clipping hn h.cont (fun t _ => h.pos t) hD).symm

theorem geometric (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (D : ℝ) (n : ℕ) :
    rest (row (raw (Hat.profile s a l) D) (fun _ => 0)) (n+1) ≤
      (∑ i ∈ s, Real.exp (-(l i * n)) * Taper.scale (a i) (l i)) / 8 := by
  have h := bank ha hl hn
  have hs := (Area.exact_bank s a l hl ((n:ℝ)+1)).2.2
  rw [add_sub_cancel_right] at hs
  rw [← hs.tsum_eq,← tsum_div_const]
  refine Summable.tsum_le_tsum ?_ (shift (rows h D (x:=fun _ => 0) summable_zero) (n+1))
    (hs.summable.div_const 8)
  intro i
  let j := i+(n+1)
  have hz : Risk.loss (Hat.hat (Hat.profile s a l) j) = 0 :=
    max_eq_right (neg_nonpos.mpr (hats h j).1)
  have ht : Link.integral (Hat.profile s a l) j 0 0 ≤ Hat.profile s a l j / 8 := by
    rw [← Direct.all_poles s a l 1,Theory.represent _ _ 0 0,sub_zero]
    exact Theory.sag ha hl false 1 j
  change row (raw (Hat.profile s a l) D) (fun _ => 0) j ≤ _
  simpa only [row,penalty,raw,Moments.weights,mul_zero,add_zero,sub_zero,hz,j,
    Nat.cast_add,Nat.cast_one] using ht

/-- Extending by zero charges at most the indicated geometric remainder,
independent of the width. -/
theorem endpoint (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) (n : ℕ) :
    Objective.optimum (Hat.profile s a l) Infimum.full D ≤
      FiniteDual.optimum (Hat.profile s a l) (n+1) D +
      (∑ i ∈ s, Real.exp (-(l i * n)) * Taper.scale (a i) (l i)) / 8 :=
  (lower (bank ha hl hn) hD n).trans (add_le_add le_rfl (geometric ha hl hn D n))

theorem widths (h : Regular p) (hD : 0 ≤ D) {d : ℝ}
    (hd : min D (1/16) ≤ d) (hu : d ≤ D) :
    Objective.optimum p Infimum.full d = Objective.optimum p Infimum.full D := by
  have hz : 0 ≤ d := (le_min hD (by norm_num : (0:ℝ) ≤ 1/16)).trans hd
  have eq : min d (1/16) = min D (1/16) :=
    le_antisymm (min_le_min hu le_rfl) (le_min hd (min_le_right _ _))
  rw [clipping h hz,eq]
  exact (clipping h hD).symm

#print axioms bank
#print axioms rows
#print axioms price
#print axioms hats
#print axioms comparison
#print axioms before
#print axioms split
#print axioms minimum
#print axioms positive
#print axioms truncate
#print axioms extension
#print axioms lower
#print axioms exhaustion
#print axioms converges
#print axioms clipping
#print axioms geometric
#print axioms endpoint
#print axioms widths
end
end Periodic.KernelLimit

