import Boxes133
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Filter133.Boxes
open Finset (range sum_range_succ sum_nonneg sum_le_sum sum_add_distrib mul_sum)
namespace Filter135.Root
noncomputable section
set_option maxHeartbeats 1300000

def trial (s a b : ℝ) := (max 0 (b-s*a))^2/(1-s^2)
def charge (u v x y : ℝ) := u*(max 0 (-x))^2 + v*(max 0 y)^2

theorem compare {s r a b : ℝ} (hr : 0 < r) (hu : r < 1)
    (hs : 0 ≤ s) (ht : s ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    val r a b ≤ trial s a b := by
  have hp : 0 < 1-s^2 := by nlinarith
  have hq : 0 < 1-r^2 := by nlinarith
  have hx := mul_le_mul_of_nonneg_right ht ha
  have hy := mul_le_mul_of_nonneg_right ht hb
  unfold val trial
  split
  · exact div_nonneg (sq_nonneg _) hp.le
  · rename_i h
    have hz : 0 ≤ b-s*a := by linarith
    rw [max_eq_right hz]
    split
    · apply (le_div_iff₀ hp).mpr
      linarith only [sq_nonneg (a-s*b)]
    · rename_i h'
      apply (div_le_div_iff₀ hq hp).mpr
      have hf := mul_nonneg (show 0 ≤ a-s*b by linarith) (show 0 ≤ b-r*a by linarith)
      have hg := mul_nonneg (show 0 ≤ a-r*b by linarith) hz
      linarith only [mul_nonneg (sub_nonneg.mpr ht) (add_nonneg hf hg)]

theorem witness {r a b : ℝ} (hr : 0 < r) (hu : r < 1) (ha : 0 ≤ a) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ r ∧ val r a b = trial s a b := by
  unfold val
  split
  · rename_i h
    exact ⟨r,hr.le,le_rfl,by simp [trial,max_eq_left (sub_nonpos.mpr h)]⟩
  · rename_i h
    have hb := (mul_nonneg hr.le ha).trans_lt (lt_of_not_ge h)
    split
    · rename_i hj
      let s := a/b
      have hs : 0 ≤ s := div_nonneg ha hb.le
      have ht : s ≤ r := (div_le_iff₀ hb).mpr hj.le
      have he : a-s*b = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hb.ne').symm
      have hz : 0 ≤ b-s*a := by linarith [mul_le_mul_of_nonneg_right ht ha]
      have hp : 0 < 1-s^2 := by nlinarith
      refine ⟨s,hs,ht,?_⟩
      unfold trial
      rw [max_eq_right hz,eq_div_iff hp.ne']
      linarith only [congrArg (fun x : ℝ => x^2) he]
    · exact ⟨r,hr.le,le_rfl,by rw [trial,max_eq_right (show 0 ≤ b-r*a by linarith)]⟩

theorem scale {i : ℝ} (hi : 272 ≤ i) :
    1/((i-7)/24)+((i-21)/(i+3))^2/((i-9)/24) ≤ 1-((i-21)/(i+3))^2 := by
  have h₁ : 0 < i-7 := by linarith
  have h₂ : 0 < i-9 := by linarith
  have h₃ : 0 < i+3 := by linarith
  field_simp
  nlinarith [sq_nonneg (i-272)]

theorem weighted {u v x y s r : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hr : 0 < r) (ht : r < 1) (hs : 0 ≤ s) (hl : s ≤ r)
    (hp : 1/v+r^2/u ≤ 1-r^2) :
    ((max 0 y + s*max 0 (-x)) / Real.sqrt (1-s^2))^2 ≤ charge u v x y := by
  have hn : 0 < 1-s^2 := by nlinarith
  have hc : 0 ≤ charge u v x y := by unfold charge; positivity
  have h : 1/v+s^2/u ≤ 1-s^2 := by
    have h₁ : s^2 ≤ r^2 := by nlinarith
    linarith [div_le_div_of_nonneg_right h₁ hu.le]
  rw [div_pow,Real.sq_sqrt hn.le,div_le_iff₀ hn]
  apply le_trans _ (mul_le_mul_of_nonneg_left h hc)
  let X := max 0 (-x)
  let Y := max 0 y
  change (Y+s*X)^2 ≤ (u*X^2+v*Y^2)*(1/v+s^2/u)
  field_simp
  linarith only [sq_nonneg (u*X-s*v*Y)]

theorem root_trial (s a b : ℝ) :
    Real.sqrt (trial s a b) = max 0 (b-s*a)/Real.sqrt (1-s^2) := by
  rw [trial, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (le_max_left _ _)]

theorem step {u v r a b A B : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hr : 0 < r) (ht : r < 1) (hp : 1/v+r^2/u ≤ 1-r^2)
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt (val r A B) ≤ Real.sqrt (val r a b) + Real.sqrt (charge u v (A-a) (B-b)) := by
  obtain ⟨s,hs,hl,hh⟩ := witness (b:=b) hr ht ha
  apply le_trans (Real.sqrt_le_sqrt (compare hr ht hs hl hA hB))
  rw [hh, root_trial, root_trial]
  have hc := Real.le_sqrt_of_sq_le (weighted (x:=A-a) (y:=B-b) hu hv hr ht hs hl hp)
  apply le_trans _ (add_le_add le_rfl hc)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply max_le
  · exact add_nonneg (le_max_left _ _) (add_nonneg (le_max_left _ _)
      (mul_nonneg hs (le_max_left _ _)))
  · linarith only [le_max_right (0:ℝ) (b-s*a),le_max_right (0:ℝ) (B-b),
      mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (-(A-a))) hs]

theorem pos {r a b : ℝ} (hr : 0 < r) (ht : r < 1) (ha : 0 ≤ a) :
    0 ≤ val r a b := by
  obtain ⟨s,hs,hl,hh⟩ := witness (b:=b) hr ht ha
  rw [hh,trial]
  exact div_nonneg (sq_nonneg _) (by nlinarith)

theorem chain (n : ℕ) (x y q : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hq : ∀ i, 0 ≤ q i)
    (hs : ∀ i, Real.sqrt (y i) ≤ Real.sqrt (x i)+Real.sqrt (q i)) :
    Real.sqrt (∑ i ∈ range n, y i) ≤
      Real.sqrt (∑ i ∈ range n, x i) + Real.sqrt (∑ i ∈ range n, q i) := by
  let z := fun i => Real.sqrt (x i) * Real.sqrt (q i)
  have hh : ∀ i, y i ≤ x i + q i + 2*z i := by
    intro i
    have he := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hs i) 2
    unfold z
    linarith only [he,Real.sq_sqrt (hx i),Real.sq_sqrt (hy i),Real.sq_sqrt (hq i)]
  have hsum := sum_le_sum (s:=range n) (fun i _ => hh i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at hsum
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (range n)
    (r:=z) (fun i _ => hx i) (fun i _ => hq i) (by
      intro i _
      dsimp [z]
      rw [mul_pow,Real.sq_sqrt (hx i), Real.sq_sqrt (hq i)])
  have hp := sum_nonneg (s:=range n) (fun i _ => hx i)
  have hm := sum_nonneg (s:=range n) (fun i _ => hq i)
  have he := Real.le_sqrt_of_sq_le hc
  rw [Real.sqrt_mul hp] at he
  apply (Real.sqrt_le_iff).mpr
  exact ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    by linarith only [hsum,he,Real.sq_sqrt hp,Real.sq_sqrt hm]⟩

theorem pieces (x : ℝ) : (max 0 x)^2+(max 0 (-x))^2=x^2 := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h)]
    ring

def C (w h : ℕ → ℝ) (i : ℕ) := charge (w i) (w (i+1)) (h i) (h (i+1))
def total (w h : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n+1), w i * (h i)^2

theorem slots (n : ℕ) (w h : ℕ → ℝ) (hw : ∀ i, 0 < w i) :
    ∑ i ∈ range n, C w h i ≤ total w h n := by
  have d (m : ℕ) : (∑ i ∈ range m, C w h i) + w m * (max 0 (-h m))^2 ≤ total w h m := by
    induction m with
    | zero =>
      simp [total]
      exact mul_le_mul_of_nonneg_left (by linarith [pieces (h 0),sq_nonneg (max 0 (h 0))]) (hw 0).le
    | succ m ih =>
      rw [sum_range_succ, C, charge]
      unfold total at *
      rw [sum_range_succ (n:=m+1)]
      linarith only [ih,congrArg (fun t : ℝ => w (m+1)*t) (pieces (h (m+1)))]
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (hw n).le (sq_nonneg _))) (d n)

theorem one_way (n : ℕ) (r w x y : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 < r i) (ht : ∀ i, r i < 1)
    (hp : ∀ i, 1/w (i+1)+(r i)^2/w i ≤ 1-(r i)^2)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    Real.sqrt (path r y n) ≤ Real.sqrt (path r x n)+Real.sqrt (total w (y-x) n) := by
  apply le_trans _ (add_le_add le_rfl (Real.sqrt_le_sqrt (slots n w (y-x) hw)))
  apply chain n (fun i => val (r i) (x i) (x (i+1))) (fun i => val (r i) (y i) (y (i+1)))
  · intro i
    exact pos (hr i) (ht i) (hx i)
  · intro i
    exact pos (hr i) (ht i) (hy i)
  · intro i
    unfold C charge
    exact add_nonneg (mul_nonneg (hw _).le (sq_nonneg _)) (mul_nonneg (hw _).le (sq_nonneg _))
  · intro i
    exact step (hw i) (hw (i+1)) (hr i) (ht i) (hp i) (hx i) (hy i) (hy (i+1))

theorem both_ways (n : ℕ) (r w x y : ℕ → ℝ)
    (hw : ∀ i, 0 < w i) (hr : ∀ i, 0 < r i) (ht : ∀ i, r i < 1)
    (hp : ∀ i, 1/w (i+1)+(r i)^2/w i ≤ 1-(r i)^2)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (Real.sqrt (path r y n) - Real.sqrt (path r x n))^2 ≤ total w (y-x) n := by
  have h := one_way n r w x y hw hr ht hp hx hy
  have g := one_way n r w y x hw hr ht hp hy hx
  have p : total w (x-y) n = total w (y-x) n := by
    unfold total
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.sub_apply, Pi.sub_apply]
    ring
  rw [p] at g
  have hq : 0 ≤ total w (y-x) n :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  have e := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)
  linarith only [e,Real.sq_sqrt hq]

def idx (j : ℝ) (i : ℕ) := j+2*(i:ℝ)
def mult (j : ℝ) (i : ℕ) := (idx j i - 21)/(idx j i+3)
def weights (j : ℝ) (i : ℕ) := (idx j i-9)/24

theorem physical (j : ℝ) (n : ℕ) (x y : ℕ → ℝ)
    (hj : 272 ≤ j) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (Real.sqrt (path (mult j) y n) - Real.sqrt (path (mult j) x n))^2 ≤
      total (weights j) (y-x) n := by
  have h (i : ℕ) : 272 ≤ idx j i := by
    unfold idx
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  apply both_ways n (mult j) (weights j) x y _ _ _ _ hx hy
  · intro i
    unfold weights
    linarith [h i]
  · intro i
    exact div_pos (by linarith [h i]) (by linarith [h i])
  · intro i
    exact (div_lt_one (by linarith [h i] : 0 < idx j i+3)).mpr (by linarith)
  · intro i
    have he : weights j (i+1) = (idx j i-7)/24 := by
      unfold weights idx
      rw [Nat.cast_add,Nat.cast_one]
      ring
    rw [he]
    exact scale (h i)

theorem weight_log (i h d : ℝ) (hi : 270 ≤ i) (hh : |h| ≤ d/i) :
    ((i-7)/24)*h^2 ≤ (d^2/48)*(Real.log (i+1)-Real.log (i-1)) := by
  have hx : 0 < i-1 := by linarith
  have hy : 0 < i+1 := by linarith
  have hz : 0 < i := by linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at he
  have hg : 2/(i+1) ≤ Real.log (i+1)-Real.log (i-1) := by
    have hf : 2/(i+1)+(i-1)/(i+1) = 1 := by field_simp; ring
    linarith
  have hm := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hm
  apply le_trans (mul_le_mul_of_nonneg_left hm (show 0 ≤ (i-7)/24 by linarith))
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (show 0 ≤ d^2/48 by positivity))
  field_simp
  nlinarith [mul_nonneg (sq_nonneg d) hz.le]

theorem sum_log (n : ℕ) (j d : ℝ) (h : ℕ → ℝ)
    (hj : 272 ≤ j) (he : ∀ i < n+1, |h i| ≤ d/(idx j i-2)) :
    total (weights j) h n ≤ (d^2/48)*(Real.log (idx j n-1)-Real.log (j-3)) := by
  have single (i : ℕ) (hi : i < n+1) : weights j i * (h i)^2 ≤
      (d^2/48)*(Real.log (idx j (i+1)-3)-Real.log (idx j i-3)) := by
    have hb : 270 ≤ idx j i-2 := by unfold idx; linarith [Nat.cast_nonneg (α:=ℝ) i]
    have t := weight_log _ _ _ hb (he i hi)
    have ha : idx j i-2+1 = idx j (i+1)-3 := by
      unfold idx
      rw [Nat.cast_add,Nat.cast_one]
      ring
    rw [ha,show idx j i-2-1 = idx j i-3 by ring,
      show (idx j i-2-7)/24 = weights j i by unfold weights; ring] at t
    exact t
  apply le_trans (sum_le_sum (s:=range (n+1)) (fun i hi => single i (Finset.mem_range.mp hi)))
  rw [← mul_sum,Finset.sum_range_sub (fun i => Real.log (idx j i-3)),
    show idx j 0 = j by simp [idx],
    show idx j (n+1)-3 = idx j n-1 by unfold idx; rw [Nat.cast_add,Nat.cast_one];ring]

theorem uniform (j d : ℝ) (n : ℕ) (x y : ℕ → ℝ)
    (hj : 272 ≤ j) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hk : idx j n-2 < 2*j-8) (he : ∀ i < n+1, |y i-x i| ≤ d/(idx j i-2)) :
    (Real.sqrt (path (mult j) y n) - Real.sqrt (path (mult j) x n))^2 ≤
      d^2*(Real.log 2/48) := by
  have hu := sum_log n j d (y-x) hj he
  have hb : 0 < idx j n-1 := by unfold idx; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hp : 0 < j-3 := by linarith
  have hc : (idx j n-1)/(j-3) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  have hl := Real.log_le_log (div_pos hb hp) hc
  rw [Real.log_div hb.ne' hp.ne'] at hl
  apply (physical j n x y hj hx hy).trans (hu.trans _)
  linarith only [mul_le_mul_of_nonneg_left hl (sq_nonneg d)]

#print axioms compare
#print axioms witness
#print axioms scale
#print axioms weighted
#print axioms root_trial
#print axioms step
#print axioms pos
#print axioms chain
#print axioms pieces
#print axioms slots
#print axioms one_way
#print axioms both_ways
#print axioms physical
#print axioms weight_log
#print axioms sum_log
#print axioms uniform
end
end Filter135.Root
