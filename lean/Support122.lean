import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Filter122.Support
theorem reduce (x m t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hl : -1 ≤ x) (hm : x^2 ≤ m) (hu : m ≤ 1) :
    ((1-t^2)*x+t*(1-m))/(1-t^2*m) ≤ (x+t)/(1+t*x) := by
  have hx : 0 < 1+t*x := by nlinarith
  have h : 0 < 1-t^2 := by nlinarith
  have hd : 0 < 1-t^2*m := by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg t)]
  rw [div_le_div_iff₀ hd hx]
  linarith [mul_nonneg (mul_nonneg ht h.le) (sub_nonneg.mpr hm)]

theorem upper (x m t d u D : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hl : -1 ≤ x) (hm : x^2 ≤ m) (hu : m ≤ 1) (hd : 0 ≤ d)
    (hS : u ≤ ((1-t^2)*x+t*(1-m))/(1-t^2*m)) (he : x-d ≤ D) :
    u - (1-t^2)/(1+t*d)^2 * D ≤ (t+d)/(1+t*d) := by
  have hx : 0 < 1+t*x := by nlinarith
  have h : 0 < 1-t^2 := by nlinarith
  have hb : 0 < 1+t*d := by positivity
  have h1 := hS.trans (reduce x m t ht ht' hl hm hu)
  have h2 : (x+t)/(1+t*x) ≤ (t+d)/(1+t*d)+(1-t^2)/(1+t*d)^2*(x-d) := by
    rw [div_le_iff₀ hx]
    field_simp
    linarith [mul_nonneg (mul_nonneg ht h.le) (sq_nonneg (x-d))]
  linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ (1-t^2)/(1+t*d)^2 by positivity)]

theorem zero_data (target answer : ℝ) :
    target ≤ max |target-answer| |-target-answer| := by
  apply le_of_not_gt
  intro hh
  rw [max_lt_iff] at hh
  linarith [le_abs_self (target-answer),neg_le_abs (-target-answer)]

#print axioms reduce
#print axioms upper
#print axioms zero_data

-- For the real Pick problem the upper bound holds against every nuisance parameter x.
def admissible (t d u x D : ℝ) : Prop :=
  |u| ≤ 1 ∧ |x| ≤ 1 ∧ |u-x| ≤ t*(1-x*u) ∧ |x-D| ≤ d

def succeeds (t d L : ℝ) (A : ℝ → ℝ) : Prop :=
  ∀ u x D, admissible t d u x D → |u - A D| ≤ L

theorem real_minimax (t d : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    succeeds t d ((t+d)/(1+t*d)) (fun D => (1-t^2)/(1+t*d)^2 * D) ∧
    ∀ L A, succeeds t d L A → (t+d)/(1+t*d) ≤ L := by
  have aux : ∀ u x D, admissible t d u x D →
      u - (1-t^2)/(1+t*d)^2 * D ≤ (t+d)/(1+t*d) := by
    rintro u x D ⟨_, h, hp, he⟩
    rw [abs_le] at h hp he
    have hx : 0 < 1+t*x := by nlinarith [h.left]
    have hb : 0 < 1+t*d := by positivity
    have hu : u ≤ (x+t)/(1+t*x) := by
      rw [le_div_iff₀ hx]
      linarith [hp.right]
    have h1 : (x+t)/(1+t*x) ≤ (t+d)/(1+t*d)+(1-t^2)/(1+t*d)^2*(x-d) := by
      rw [div_le_iff₀ hx]
      field_simp
      linarith [mul_nonneg (mul_nonneg ht (show 0 ≤ 1-t^2 by nlinarith)) (sq_nonneg (x-d))]
    have h2 : 0 ≤ (1-t^2)/(1+t*d)^2 :=
      div_nonneg (by nlinarith) (sq_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (show x-d ≤ D by linarith [he.right]) h2]
  constructor
  · intro u x D h
    rw [abs_le]
    have h' : admissible t d (-u) (-x) (-D) := by
      simpa only [admissible, abs_neg, neg_mul_neg, show -u - -x = -(u-x) by ring, show -x - -D = -(x-D) by ring] using h
    exact ⟨by linarith [aux (-u) (-x) (-D) h'], aux u x D h⟩
  · intro L A hA
    let b := (t+d)/(1+t*d)
    have hp : 0 < 1+t*d := by positivity
    have h : b ≤ 1 := by
      dsimp [b]
      rw [div_le_iff₀ hp]
      nlinarith
    have hl : d ≤ b := by
      dsimp [b]
      rw [le_div_iff₀ hp]
      linarith [mul_nonneg ht (show 0 ≤ 1-d^2 by nlinarith)]
    have eq : b-d = t*(1-d*b) := by
      dsimp [b]
      field_simp
      ring
    have adm : admissible t d b d 0 := by
      unfold admissible
      rw [abs_of_nonneg (hd.trans hl), abs_of_nonneg hd, abs_of_nonneg (sub_nonneg.mpr hl), sub_zero, abs_of_nonneg hd]
      exact ⟨h, hd', eq.le, le_rfl⟩
    have adm' : admissible t d (-b) (-d) 0 := by
      simpa only [admissible, abs_neg, neg_mul_neg, sub_zero, show -b - -d = -(b-d) by ring] using adm
    exact (zero_data b (A 0)).trans (max_le (hA b d 0 adm) (hA (-b) (-d) 0 adm'))

#print axioms real_minimax
end Filter122.Support
