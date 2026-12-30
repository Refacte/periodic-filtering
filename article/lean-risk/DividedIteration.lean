import DividedBound
namespace Periodic.DividedIteration
noncomputable section
open Finset
set_option maxHeartbeats 1800000

variable {ι : Type} (w : ι → ℕ) (S : Finset ι) (K : ι → ι → ℝ) (A : ι → ℝ)

def transform (q : ι → ℝ) (b : ι) := ∑ a ∈ S, q a * K a b

def update (m : ℕ) (q : ι → ℝ) (b : ι) :=
  if w b < m then A b - transform S K q b else 0

def sweep (m : ℕ) : ℕ → (ι → ℝ)
  | 0 => fun _ => 0
  | n+1 => update w S K A m (sweep m n)

theorem local_step (m n : ℕ) (upper : ∀ a ∈ S, ∀ b, w b ≤ w a → K a b = 0)
    (x y : ι → ℝ) (he : ∀ a, w a < n → x a = y a) (b : ι) (hb : w b < n+1) :
    update w S K A m x b = update w S K A m y b := by
  have h : transform S K x b = transform S K y b := by
    apply sum_congr rfl
    intro a ha
    by_cases hl : w a < n
    · rw [he a hl]
    · rw [upper a ha b (by omega), mul_zero, mul_zero]
  unfold update
  rw [h]

theorem stable (m n : ℕ) (upper : ∀ a ∈ S, ∀ b, w b ≤ w a → K a b = 0)
    (x : ι → ℝ) (b : ι) (hb : w b < n) :
    sweep w S K A m n b = ((update w S K A m)^[n] x) b := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    rw [sweep,Function.iterate_succ_apply']
    exact local_step w S K A m n upper _ _ ih b hb

theorem fixed (m : ℕ) (upper : ∀ a ∈ S, ∀ b, w b ≤ w a → K a b = 0) :
    update w S K A m (sweep w S K A m m) = sweep w S K A m m := by
  have h (n : ℕ) (b : ι) (hb : w b < n) :
      sweep w S K A m (n+1) b = sweep w S K A m n b := by
    induction n generalizing b with
    | zero => omega
    | succ n ih =>
      exact local_step w S K A m n upper _ _ ih b hb
  funext b
  by_cases hb : w b < m
  · exact h m b hb
  cases m with
  | zero => simp [update,sweep]
  | succ n => simp only [sweep,update,if_neg hb]

theorem unique (m : ℕ) (upper : ∀ a ∈ S, ∀ b, w b ≤ w a → K a b = 0)
    (q : ι → ℝ) (hq : update w S K A m q = q) :
    q = sweep w S K A m m := by
  funext b
  by_cases hb : w b < m
  · have e := stable w S K A m m upper q b hb
    rw [Function.iterate_fixed hq] at e
    exact e.symm
  · nth_rw 1 [← hq]
    rw [← fixed w S K A m upper]
    simp [update,hb]

#print axioms local_step
#print axioms stable
#print axioms fixed
#print axioms unique
end
end Periodic.DividedIteration
