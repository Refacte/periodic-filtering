import MatchedOrbit
namespace Periodic.MatchedProjection
open CriticalChains MatchedOrbit Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {r u v w : ℝ} {s : ℕ}

/-- The forward comparison of negative parts remains valid after crossing zero. -/
theorem forward (hv : 0 ≤ v) (i : ℕ) :
    a i ≤ neg v i ∧ neg v i - a i ≤ i*v/2 := by
  induction i with
  | zero => norm_num [a, neg, init]
  | succ i ih =>
    obtain ⟨hl,hu⟩ := neg_cell hv i
    obtain ⟨h1,h2⟩ := left_cell (left i).1 ih.1 (min_le_right _ _)
    rw [a, Nat.cast_succ]
    exact ⟨h1.trans hl, by linarith [ih.2]⟩

theorem inverse_cell (hu : 0 ≤ u) (hw : 0 ≤ w) (h : F u ≤ F w) :
    u ≤ w ∧ w-u ≤ F w-F u := by
  unfold F at h ⊢
  have he : u ≤ w := by
    by_contra! hs
    nlinarith [pow_le_pow_left₀ hw hs.le 2]
  exact ⟨he, by linarith [pow_le_pow_left₀ hu he 2]⟩

/-- The reverse comparison of positive parts starts at the endpoint.
    It also holds beyond the cut and beyond the start of the physical orbit. -/
theorem backward (hv : 0 ≤ v) (hr : 0 < r) (hz : 0 ≤ x v s) (hzr : x v s ≤ r)
    (hd : r - x v s ≤ 5*v/8) (i : ℕ) :
    pos v s i ≤ b r i ∧ b r i - pos v s i ≤ (5/8 + (i:ℝ)/2)*v := by
  induction i with
  | zero =>
    rw [b, pos, Nat.sub_zero, max_eq_left hz, Nat.cast_zero]
    exact ⟨hzr, by linarith⟩
  | succ i ih =>
    obtain ⟨hl,hu⟩ := pos_cell hv s i
    obtain ⟨_,hp,he⟩ := reverse_step hr i
    obtain ⟨h1,h2⟩ := inverse_cell (show 0 ≤ pos v s (i+1) from le_max_right _ _) hp.le
      ((hl.trans ih.1).trans he.ge)
    rw [Nat.cast_succ]
    exact ⟨h1, by linarith [ih.2]⟩

theorem positive_size (hr : 0 < r) (hu : r ≤ 23/10) (i : ℕ) :
    b r (i+1) ≤ 7/5 := by
  have hi : b r i ≤ r := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have he := (reverse_step hr i).2.2
      unfold F at he
      nlinarith
  have he := (reverse_step hr i).2.2
  unfold F at he
  nlinarith

theorem forward_weight (hv : 0 ≤ v) (i : ℕ) :
    |a i| * (neg v i-a i) ≤ v := by
  have h := mul_le_mul_of_nonneg_left (forward hv i).2 (abs_nonneg (a i))
  linarith only [h, mul_le_mul_of_nonneg_right (left_decay i) hv]

theorem backward_weight (hv : 0 ≤ v) (hr : 0 < r) (hu : r ≤ 23/10)
    (hz : 0 ≤ x v s) (hzr : x v s ≤ r) (hd : r - x v s ≤ 5*v/8) (i : ℕ) :
    b r (i+1)*(b r (i+1)-pos v s (i+1)) ≤ 3*v := by
  have hh := mul_le_mul_of_nonneg_left (backward hv hr hz hzr hd (i+1)).2
    (reverse_step hr i).2.1.le
  have hb := right_decay hr (show r ≤ 4 by linarith) (i+1)
  linarith only [hh, mul_le_mul_of_nonneg_right hb hv,
    mul_le_mul_of_nonneg_right (positive_size hr hu i) hv, hv]

theorem negative_squares (n : ℕ) : (∑ i ∈ range n, (a i)^2) = 2*(a n+1) := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [sum_range_succ, ih, a, F]
    ring

theorem positive_squares (hr : 0 < r) (n : ℕ) :
    (∑ i ∈ range n, (b r (i+1))^2) = 2*(r-b r n) := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    have he := (reverse_step hr n).2.2
    rw [sum_range_succ, ih]
    unfold F at he
    linarith

theorem energy (v : ℝ) (s : ℕ) :
    (∑ i ∈ range s, ((x v i)^2+v)) = 2*(x v s+1) := by
  induction s with
  | zero => simp [init]
  | succ s ih =>
    rw [sum_range_succ, ih, step]
    ring

#print axioms forward
#print axioms inverse_cell
#print axioms backward
#print axioms positive_size
#print axioms forward_weight
#print axioms backward_weight
#print axioms negative_squares
#print axioms positive_squares
#print axioms energy
end
end Periodic.MatchedProjection

