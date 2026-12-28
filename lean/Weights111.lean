import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter111.Weights
set_option maxHeartbeats 1600000

-- Row n in this definition is the row of order n+1, with slots 1 through n+1.
def step (β : ℝ) (n : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1-β*k/((n:ℝ)+1))*f k + β*k/((n:ℝ)+1)*f (k+1)

def row (β : ℝ) : ℕ → (ℕ → ℝ) → ℝ
| 0, f => f 1
| n+1, f => row β n (step β n f)

theorem probabilities (β : ℝ) (hb : 0 < β) (hc : β < 1)
    (n k : ℕ) (hk : 1 ≤ k) (ht : k ≤ n+1) :
    0 < β*k/((n:ℝ)+1) ∧ 0 < 1-β*k/((n:ℝ)+1) := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  have u : (k:ℝ) ≤ n+1 := by exact_mod_cast ht
  have v := mul_lt_mul_of_pos_right hc h
  constructor
  · positivity
  · apply sub_pos.mpr
    rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)]
    linarith

theorem constants (β c : ℝ) (n : ℕ) :
    row β n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : step β n (fun _ => c) = fun _ => c := by
      funext k
      unfold step
      ring
    rw [row,he,ih]

theorem strictPositive (β : ℝ) (hb : 0 < β) (hc : β < 1)
    (n : ℕ) (f : ℕ → ℝ) (hf : ∀ k, 1 ≤ k → k ≤ n+1 → 0 ≤ f k)
    (somePos : ∃ k, 1 ≤ k ∧ k ≤ n+1 ∧ 0 < f k) : 0 < row β n f := by
  induction n generalizing f with
  | zero =>
    obtain ⟨k,hk,hu,hp⟩ := somePos
    have he : k=1 := by omega
    subst k
    exact hp
  | succ n ih =>
    rw [row]
    apply ih
    · intro k hk ht
      obtain ⟨hp,hq⟩ := probabilities β hb hc n k hk ht
      exact add_nonneg (mul_nonneg hq.le (hf k hk (by omega)))
        (mul_nonneg hp.le (hf (k+1) (by omega) (by omega)))
    · obtain ⟨k,hk,hu,hf'⟩ := somePos
      by_cases ht : k ≤ n+1
      · obtain ⟨hp,hq⟩ := probabilities β hb hc n k hk ht
        exact ⟨k,hk,ht,add_pos_of_pos_of_nonneg (mul_pos hq hf')
          (mul_nonneg hp.le (hf (k+1) (by omega) (by omega)))⟩
      · have he : k=n+1+1 := by omega
        subst k
        obtain ⟨hp,hq⟩ := probabilities β hb hc n (n+1) (by omega) (by omega)
        exact ⟨n+1,by omega,by omega,add_pos_of_nonneg_of_pos
          (mul_nonneg hq.le (hf (n+1) (by omega) (by omega))) (mul_pos hp hf')⟩

theorem linearity (β a b : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    row β n (fun j => a*f j+b*g j) = a*row β n f + b*row β n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have e : step β n (fun j => a*f j+b*g j) =
        fun j => a*step β n f j+b*step β n g j := by
      funext j
      unfold step
      ring
    rw [row,e,ih,row,row]

#print axioms probabilities
#print axioms constants
#print axioms strictPositive
#print axioms linearity
end Filter111.Weights
end
