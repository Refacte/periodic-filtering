import Setup
import Link
import Green

namespace Periodic.Theory
noncomputable section
open Grid Setup
set_option maxHeartbeats 1500000
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k j : ℕ} {b : Bool}

theorem slow_le (s : Finset ι) (l : ι → ℝ) : slow s l ⊆ s := Finset.filter_subset _ _
theorem fast_le (s : Finset ι) (l : ι → ℝ) : fast s l ⊆ s := Finset.filter_subset _ _

theorem wt_range (b : Bool) (k : ℕ) (x : ℝ) : 0 ≤ w b k x ∧ w b k x ≤ 1 := by
  cases b
  · simp [w]
  · have h := Taper.cut_mem ((x-4*k)/k)
    simp only [w,if_true]
    constructor <;> linarith [h.1,h.2]

theorem drop_w (b : Bool) (k : ℕ) : Antitone (w b k) := by
  intro x y h
  unfold w
  split
  · exact sub_le_sub_left (Taper.cut_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right h _) (by positivity))) _
  · exact le_rfl

theorem positive (ha : ∀ i ∈ s, 0 ≤ a i) (l : ι → ℝ) (x : ℝ) :
    0 ≤ Hat.profile s a l x := Finset.sum_nonneg fun _ hi =>
      mul_nonneg (ha _ hi) (Real.exp_pos _).le

theorem falling (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) :
    Antitone (Hat.profile s a l) := by
  intro x y h
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h (hl _ hi).le))) (ha _ hi)

theorem nn (ha : ∀ i ∈ s, 0 ≤ a i) (l : ι → ℝ) (b : Bool) (k : ℕ) (x : ℝ) :
    0 ≤ prof s a l b k x := mul_nonneg (wt_range b k x).1 (positive ha _ _)

theorem mono (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (b : Bool) (k : ℕ) :
    Antitone (prof s a l b k) := by
  intro x y h
  exact mul_le_mul (drop_w b k h) (falling ha hl h) (positive ha _ _) (wt_range b k _).1

theorem cont (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k : ℕ) :
    Continuous (prof s a l b k) := by
  cases b
  · have h : prof s a l false k = Hat.profile s a l := by ext; simp [prof,w]
    rw [h]; exact Hat.profile_cont s a l
  · exact Hat.recent_cont s a l k

theorem partition (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k : ℕ) (x : ℝ) :
    prof s a l b k x = prof (slow s l) a l b k x + prof (fast s l) a l b k x := by
  unfold prof Hat.profile slow fast
  rw [← mul_add]
  congr 1
  simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not s (fun i => l i ≤ α)
    (fun i => a i * Real.exp (-(l i * x)))).symm

theorem between (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (b : Bool) (k j : ℕ) {x : ℝ} (hx : (j:ℝ) ≤ x) :
    prof (slow s l) a l b k x ≤ prof s a l b k x ∧
    prof s a l b k x ≤ prof (slow s l) a l b k x + G s a l j := by
  have f : ∀ i ∈ fast s l, 0 ≤ a i := fun i hi => ha i (fast_le _ _ hi)
  have g : ∀ i ∈ fast s l, 0 < l i := fun i hi => hl i (fast_le _ _ hi)
  rw [partition s a l b k x]
  exact ⟨le_add_of_nonneg_right (nn f l b k x),add_le_add le_rfl
    ((mul_le_of_le_one_left (positive f l x) (wt_range b k x).2).trans (falling f g hx))⟩

theorem decay (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (b : Bool) (k : ℕ) : Summable (A s a l b k) := by
  have hs : Summable (fun j : ℕ => Hat.profile s a l j) := by
    simpa only [add_zero] using (Area.exact_bank s a l hl 0).2.2.summable
  exact Summable.of_nonneg_of_le (fun j => nn ha _ _ _ j)
    (fun j => mul_le_of_le_one_left (positive ha l j) (wt_range b k j).2) hs

theorem hats_sum (s : Finset ι) (a l : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i)
    (b : Bool) (hk : 1 ≤ k) : Summable (Hat.hat (prof s a l b k)) := by
  cases b
  · have h : prof s a l false k = Hat.profile s a l := by ext; simp [prof,w]
    rw [h]
    exact (Hat.total_mass s a l hl).summable
  · change Summable (Hat.hat (Hat.recent s a l k))
    apply (summable_nat_add_iff (5*k+1)).mp
    simp only [Realization.recent_zero s a l k (Nat.le_add_left (5*k+1) _) hk]
    exact summable_zero

def q (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k j : ℕ) :=
  if k ≤ j ∧ reg b k j ∧ |v (slow s l) a l b k j| ≤ 1/16384
  then -v (slow s l) a l b k j/16 else 0

def book (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (b : Bool)
    (hk : 1 ≤ k) (D : ℝ) : Data where
  density := A (slow s l) a l b k
  hats := Hat.hat (prof s a l b k)
  price := q s a l b k
  width := min D (1/8)
  cell := Link.integral (prof s a l b k)
  nonneg j := nn (s:=slow s l) (fun i hi => ha i (slow_le _ _ hi)) _ _ _ _
  decay := decay (s:=slow s l) (fun i hi => ha i (slow_le _ _ hi))
    (fun i hi => hl i (slow_le _ _ hi)) _ _
  bounded := by
    refine ⟨1,fun j => ?_⟩
    unfold q
    split
    · rename_i h
      rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<16)]
      linarith [h.2.2]
    · norm_num
  origin := by unfold q; rw [if_neg (by omega)]

def K (p : ℝ → ℝ) (j : ℕ) (x y : ℝ) := Physical.kernel (Physical.cells p j) x y

theorem kernel {p : ℝ → ℝ} (hp : Continuous p) (j : ℕ) (x y : ℝ) :
    Local.Cell (K p j x y) (deriv (K p j x y)) (Physical.cells p j) := by
  have h : Continuous (Physical.cells p j) := hp.comp (continuous_const.add continuous_id')
  unfold K
  refine ⟨continuous_iff_continuousAt.mpr (fun t => (Physical.kernel_deriv h x y t).continuousAt),
    ?_,?_,?_⟩
  · rw [Physical.derivative h]
    exact (Physical.primitive_cont h).add continuous_const
  · intro t _
    rw [Physical.derivative h]
    exact Physical.kernel_deriv h x y t
  · intro t _
    rw [Physical.derivative h]
    exact (Physical.primitive_deriv h t).add_const _

theorem represent (p : ℝ → ℝ) (j : ℕ) (x y u v : ℝ) :
    Link.integral p j u v = Local.normCell (K p j x y) (u-x) (v-y) := by
  apply intervalIntegral.integral_congr
  intro t _
  apply congrArg abs
  unfold K Local.line
  rw [Physical.chord _ u v, Physical.chord _ x y]
  ring

theorem sag (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (b : Bool) (k j : ℕ) :
    Local.normCell (K (prof s a l b k) j 0 0) 0 0 ≤ A s a l b k j / 8 := by
  have h := Physical.values (Physical.cells (prof s a l b k) j) 0 0
  apply Local.green (kernel (cont _ _ _ _ _) j 0 0) h.1 h.2
  intro t ht
  unfold Physical.cells
  rw [abs_of_nonneg (nn ha _ _ _ _)]
  exact mono ha hl b k (by linarith [ht.1] : (j:ℝ) ≤ j+t)

theorem sums (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (b : Bool)
    (hk : 1 ≤ k) (D : ℝ) (x : Path) (hx : Summable x) :
    Summable (row (book ha hl b hk D) x) := by
  have hs := Link.taps hx (hats_sum s a l hl b hk)
  refine Summable.add (f:=fun j => Link.integral (prof s a l b k) j (x j) (x (j+1)))
    ?_ ((Risk.summable_loss hs).mul_left (min D (1/8)))
  apply Summable.of_nonneg_of_le _ _ ((hx.abs.add (shift hx.abs 1)).add ((decay ha hl b k).div_const 8))
  · intro j
    apply intervalIntegral.integral_nonneg (by norm_num)
    exact fun t _ => abs_nonneg _
  · intro j
    rw [represent _ _ 0 0, sub_zero, sub_zero]
    exact (Local.chord (kernel (cont s a l b k) j 0 0).cont _ _).2.trans
      (add_le_add le_rfl (sag ha hl b k j))

#print axioms slow_le
#print axioms fast_le
#print axioms wt_range
#print axioms drop_w
#print axioms positive
#print axioms falling
#print axioms nn
#print axioms mono
#print axioms cont
#print axioms partition
#print axioms between
#print axioms decay
#print axioms hats_sum
#print axioms kernel
#print axioms represent
#print axioms sag
#print axioms sums
end
end Periodic.Theory
