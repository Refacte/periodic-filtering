import QuarticSites
namespace Periodic.QuarticMass
open QuarticSites Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {r : ℝ}

def d : ℝ := 0.253
def ratio (x : ℝ) := (x/d)^12
def weight (x : ℝ) := x^2 * ratio x

def budget := 0.402 * ratio 0.201 + d^2 + 2*d * ratio 0.228

theorem budget_lt : budget < 0.235 := by norm_num [budget,d,ratio]
theorem d_pos : 0 < d := by norm_num [d]

theorem ratio_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ratio x ≤ ratio y :=
  pow_le_pow_left₀ (div_nonneg hx d_pos.le) (div_le_div_of_nonneg_right hxy d_pos.le) _

theorem square_left (n : ℕ) :
    ∑ i ∈ range n, (leftHeight i)^2 ≤ 0.402 := by
  have h : ∑ i ∈ range n, (leftHeight i)^2 =
      2*leftHeight 0-2*leftHeight n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,left_edge]
      ring
  linarith only [h,left_start,left_pos n]

theorem square_right (hr : 0 < r) (hu : r ≤ 23/10) (n : ℕ) :
    ∑ i ∈ range n, (rightHeight r (i+1))^2 ≤ 2*d := by
  have h : ∑ i ∈ range n, (rightHeight r (i+1))^2 =
      2*rightHeight r 0-2*rightHeight r n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih]
      linarith only [right_edge hr n]
  unfold d
  linarith only [h,right_start hr hu,right_pos hr n]

theorem square (hr : 0 < r) (hu : r ≤ 23/10) (n : ℕ) :
    ∑ i ∈ range n, ((leftHeight i)^2+(rightHeight r i)^2) < 1 := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [sum_add_distrib,sum_range_succ' (fun i => (rightHeight r i)^2)]
    have h := square_right hr hu n
    unfold d at h
    linarith only [h,square_left (n+1),
      pow_le_pow_left₀ (right_pos hr 0).le (right_start hr hu) 2]

theorem gain {u : ℕ → ℝ} {y c : ℝ} (hy : ∀ i, 0 ≤ u i ∧ u i ≤ y)
    {n : ℕ} (hs : ∑ i ∈ range n, (u i)^2 ≤ c) :
    ∑ i ∈ range n, weight (u i) ≤ c*ratio y := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (by unfold ratio; positivity))
  rw [sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (ratio_mono (hy i).1 (hy i).2) (sq_nonneg _)

theorem weighted (hr : 0 < r) (hu : r ≤ 23/10) (n : ℕ) :
    ∑ i ∈ range n, (weight (leftHeight i)+weight (rightHeight r i)) ≤ budget := by
  have ha : ∀ i, 0 ≤ leftHeight i ∧ leftHeight i ≤ 0.201 :=
    fun i => ⟨(left_pos i).le,(left_dec (Nat.zero_le i)).trans left_start⟩
  have hb : ∀ i : ℕ, 0 ≤ rightHeight r (i+1) ∧ rightHeight r (i+1) ≤ 0.228 :=
    fun i => ⟨(right_pos hr _).le,(right_dec hr (show 1 ≤ i+1 by omega)).trans
      (right_second hr hu)⟩
  cases n with
  | zero => norm_num [budget,d,ratio]
  | succ n =>
    rw [sum_add_distrib,sum_range_succ' (fun i => weight (rightHeight r i))]
    have h0 : weight (rightHeight r 0) ≤ d^2 := by
      have h1 : rightHeight r 0 ≤ d := right_start hr hu
      have h2 := ratio_mono (right_pos hr 0).le h1
      have h3 : ratio d = 1 := by rw [ratio,div_self d_pos.ne',one_pow]
      rw [h3] at h2
      exact (mul_le_of_le_one_right (sq_nonneg _) h2).trans
        (pow_le_pow_left₀ (right_pos hr 0).le h1 2)
    unfold budget
    linarith only [h0,gain ha (square_left (n+1)),gain hb (square_right hr hu n)]

#print axioms budget_lt
#print axioms d_pos
#print axioms ratio_mono
#print axioms square_left
#print axioms square_right
#print axioms square
#print axioms gain
#print axioms weighted
end
end Periodic.QuarticMass

