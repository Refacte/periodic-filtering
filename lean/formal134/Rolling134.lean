import Boxes133
open Finset Filter133.Boxes
namespace Filter134.Rolling
noncomputable section
set_option maxHeartbeats 900000

def theta (h u : ℝ) := u^2 / (h + u^2)
def factor (r : ℕ → ℝ) (n : ℕ) := ∏ i ∈ range n, r i

theorem theta_mem {h : ℝ} (hp : 0 < h) (u : ℝ) :
    0 ≤ theta h u ∧ theta h u ≤ 1 := by
  unfold theta
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem propagate {h r : ℝ} (hp : 0 < h) (hr : 0 < r) (hu : r < 1) (u : ℝ) :
    theta h u * r^2 / den r (theta h u) = theta h (r*u) := by
  have hd := (bounds hr hu (theta_mem hp u).1 (theta_mem hp u).2).1
  apply (div_eq_iff hd.ne').mpr
  unfold den theta
  field_simp
  ring

theorem test_edge {h r a b : ℝ} (hp : 0 < h) (hr : 0 < r) (hu : r < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (u : ℝ) :
    theta h u * b^2 - theta h (r*u) * a^2 ≤ val r a b := by
  rw [← propagate hp hr hu u]
  exact dual_le hr hu ha hb (theta_mem hp u).1 (theta_mem hp u).2

theorem segment (r x : ℕ → ℝ) (n : ℕ) {h : ℝ} (hp : 0 < h)
    (hr : ∀ i < n, 0 < r i) (hu : ∀ i < n, r i < 1)
    (hx : ∀ i ≤ n, 0 ≤ x i) (u : ℝ) :
    theta h u * (x n)^2 - theta h (factor r n*u) * (x 0)^2 ≤ path r x n := by
  induction n generalizing u with
  | zero => simp [factor,path]
  | succ n ih =>
    have A := ih (fun i h' => hr i (Nat.lt_succ_of_lt h'))
      (fun i h' => hu i (Nat.lt_succ_of_lt h'))
      (fun i h' => hx i (Nat.le_succ_of_le h')) (r n*u)
    have B := test_edge hp (hr n n.lt_succ_self) (hu n n.lt_succ_self)
      (hx n n.le_succ) (hx (n+1) le_rfl) u
    rw [show factor r (n+1)*u = factor r n*(r n*u) by
        unfold factor; rw [prod_range_succ,mul_assoc]]
    rw [show path r x (n+1) = path r x n + val (r n) (x n) (x (n+1)) by
        unfold path; rw [sum_range_succ]]
    linarith only [A,B]

theorem head_term {h p a : ℝ} (hp : 0 < h) (ha : 0 ≤ a) (hb : a < 1)
    (guard : a = 0 ∨ |p| ≤ h) :
    theta h p * a^2 < h/(1+h) := by
  rcases guard with e|e
  · rw [e]; simp; positivity
  · have hsq : p^2 ≤ h^2 := by nlinarith [abs_le.mp e |>.1,abs_le.mp e |>.2]
    have ht : theta h p ≤ h/(1+h) := by
      unfold theta
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      linarith [mul_le_mul_of_nonneg_left hsq hp.le]
    refine (mul_le_mul_of_nonneg_right ht (sq_nonneg a)).trans_lt ?_
    exact mul_lt_of_lt_one_right (by positivity) (by nlinarith)

theorem suffix (r x : ℕ → ℝ) (n : ℕ) {h : ℝ} (hp : 0 < h)
    (hr : ∀ i < n, 0 < r i) (hu : ∀ i < n, r i < 1)
    (hx : ∀ i ≤ n, 0 ≤ x i) (ha : x 0 < 1)
    (guard : x 0 = 0 ∨ |factor r n| ≤ h)
    (budget : path r x n ≤ (1-h)/(1+h)) : x n < 1 := by
  have hv := segment r x n hp hr hu hx 1
  rw [mul_one, show theta h 1 = 1/(1+h) by unfold theta; ring] at hv
  have hb := head_term hp (hx 0 (Nat.zero_le _)) ha guard
  have ht : 1/(1+h)*(x n)^2 < (1-h)/(1+h) + h/(1+h) := by linarith
  rw [← add_div, sub_add_cancel] at ht
  by_contra! bad
  have H : 0 < 1/(1+h) := by positivity
  exact (not_le.mpr ht) (le_mul_of_one_le_right H.le (by nlinarith))

def shift (x : ℕ → ℝ) (i : ℕ) := fun j => x (i+j)

theorem rolling (r x : ℕ → ℝ) {h : ℝ} (hp : 0 < h)
    (hr : ∀ i, 0 < r i) (hu : ∀ i, r i < 1)
    (hx : ∀ i, 0 ≤ x i) (zero : x 0 = 0)
    (windows : ∀ k : ℕ, 0 < k → ∃ i, i < k ∧
      (i = 0 ∨ |factor (shift r i) (k-i)| ≤ h) ∧
      path (shift r i) (shift x i) (k-i) ≤ (1-h)/(1+h)) :
    ∀ k, x k < 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k = 0
    · simp [hk,zero]
    obtain ⟨i,hi,hg,hw⟩ := windows k (Nat.pos_of_ne_zero hk)
    have hc : shift x i 0 = x i := by simp [shift]
    have g : shift x i 0 = 0 ∨ |factor (shift r i) (k-i)| ≤ h := by
      rw [hc]
      rcases hg with hz|hz
      · left
        rw [hz,zero]
      · exact Or.inr hz
    have b := suffix (shift r i) (shift x i) (k-i) hp
      (fun j _ => hr (i+j)) (fun j _ => hu (i+j)) (fun j _ => hx (i+j))
      (by rw [hc]; exact ih i hi) g hw
    simpa only [shift,Nat.add_sub_of_le hi.le] using b

theorem numerical : (1-1/4096:ℝ)/(1+1/4096) = 4095/4097 ∧
    (4095:ℝ)/4097 > 1999/1000 * (4095/8192) := by norm_num

#print axioms theta_mem
#print axioms propagate
#print axioms test_edge
#print axioms segment
#print axioms head_term
#print axioms suffix
#print axioms rolling
#print axioms numerical
end
end Filter134.Rolling
