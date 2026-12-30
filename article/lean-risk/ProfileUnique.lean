import ProfileFlux
import ProfileStep
namespace Periodic.ProfileUnique
noncomputable section
open ProfileCell ProfileFlux Set
set_option maxHeartbeats 1800000

def root (u : ℝ) := Real.sqrt (2*u+u^2)
def start (u : ℝ) := (1+u)*root u
def boundary (u : ℝ) := 2*root u-(root u)^2-1/2+u^2

structure Solution (u : ℝ) (x : ℕ → ℝ) : Prop where
  range : u ∈ Ioo (0:ℝ) 0.05
  first : x 0 = start u
  initial : a (x 0) (x 1) + boundary u = 0
  tail : balances x
  bounded : ∃ M : ℝ, ∀ n, |x n| ≤ M

variable {x y : ℕ → ℝ} {u v : ℝ}

theorem root_mono (hu : 0 ≤ u) (huv : u < v) : root u < root v := by
  apply Real.sqrt_lt_sqrt (by nlinarith)
  nlinarith

theorem start_mono (hu : 0 ≤ u) (huv : u < v) : start u < start v := by
  unfold start
  exact mul_lt_mul_of_pos_of_nonneg (by linarith) (root_mono hu huv) (by linarith)
    (Real.sqrt_nonneg _)

theorem bound_mono (hu : 0 ≤ u) (hv : v < 0.05) (huv : u < v) :
    boundary u < boundary v := by
  have he : root v < 1 := by
    unfold root
    have ht : 0 ≤ v := hu.trans huv.le
    have hh := Real.sqrt_lt_sqrt (show 0 ≤ 2*v+v^2 by nlinarith)
      (show 2*v+v^2 < 1 by nlinarith)
    rwa [Real.sqrt_one] at hh
  have hr := root_mono hu huv
  unfold boundary
  nlinarith [mul_pos (sub_pos.mpr hr) (show 0 < 2-root v-root u by linarith)]

theorem initial_sign (hx : Solution u x) (hy : Solution v y) (h : u < v) :
    flux x y 0 < 0 := by
  unfold flux
  have e : x 0 < y 0 := by
    rw [hx.first,hy.first]
    exact start_mono hx.range.1.le h
  apply mul_neg_of_neg_of_pos (sub_neg.mpr e)
  linarith [hx.initial,hy.initial,bound_mono hx.range.1.le hy.range.2 h]

theorem parameter (hx : Solution u x) (hy : Solution v y) : u = v := by
  obtain ⟨_,bx⟩ := hx.bounded
  obtain ⟨_,by'⟩ := hy.bounded
  rcases lt_trichotomy u v with h|h|h
  · have hf := initial_sign hx hy h
    exact False.elim (hf.ne (vanishes bx by' hx.tail hy.tail hf.le 0))
  · exact h
  · have hf := initial_sign hy hx h
    exact False.elim (hf.ne (vanishes by' bx hy.tail hx.tail hf.le 0))

/-- If just the reference lies strictly between zero and a quarter,
the entire second bounded solution, with arbitrary real heights, coincides. -/
theorem unique (hx : Solution u x) (hy : Solution v y) (small : ∀ j, x j ∈ Ioo 0 (1/4)) :
    u = v ∧ x = y := by
  have e := parameter hx hy
  refine ⟨e,?_⟩
  obtain ⟨_,bx⟩ := hx.bounded
  obtain ⟨_,by'⟩ := hy.bounded
  have h : x 0 = y 0 := by rw [hx.first,hy.first,e]
  have h0 : flux x y 0 ≤ 0 := by unfold flux;rw [h,sub_self,zero_mul]
  have hz := vanishes bx by' hx.tail hy.tail h0
  ext n
  induction n with
  | zero => exact h
  | succ n ih =>
    have hl := (subtract hx.tail hy.tail n).symm
    rw [hz,hz,sub_zero,← ih] at hl
    exact ProfileStep.step hl (small n).1 (small n).2 (small (n+1)).2

#print axioms root_mono
#print axioms start_mono
#print axioms bound_mono
#print axioms initial_sign
#print axioms parameter
#print axioms unique
end
end Periodic.ProfileUnique
