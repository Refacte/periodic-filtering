import QuarticRows
import Mathlib.Tactic.IntervalCases
namespace Periodic.QuarticChain
open QuarticMass QuarticRows
noncomputable section
set_option maxHeartbeats 1400000
variable {x y a b : ℝ}

def chain (V X : ℕ → ℝ) : ℕ → ℝ
  | 0 => V 0
  | 1 => X 1 * V 1
  | 2 => X 2 * V 1 + X 1^2 * V 2
  | 3 => X 3 * V 1 + 3*X 1*X 2 * V 2 + X 1^3 * V 3
  | 4 => X 4 * V 1 + (4*X 1*X 3 + 3*X 2^2)*V 2 + 6*X 1^2*X 2*V 3 + X 1^4*V 4
  | _ => 0

theorem add (hx : |x| ≤ a) (hy : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add hx hy)
theorem mul (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg x).trans hx)
theorem pow (n : ℕ) (hx : |x| ≤ a) : |x^n| ≤ a^n := by
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hx n

theorem bound {V X A B : ℕ → ℝ} {m : ℕ} (hm : m ≤ 4)
    (hV : ∀ i ≤ m, |V i| ≤ A i) (hX : ∀ i, 1 ≤ i → i ≤ m → |X i| ≤ B i) :
    |chain V X m| ≤ chain A B m := by
  interval_cases m <;> simp only [chain] <;>
    repeat' first | apply add | apply mul | apply pow | exact hV _ (by decide)
                  | exact hX _ (by decide) (by decide) | norm_num

def space (u : ℝ) (j k : ℕ) := D j k * u^(10-2*j-k) * ratio u
def jet (u : ℝ) : ℕ → ℝ
  | 1 => f/u
  | 2 => g/u^3
  | 3 => h/u^5
  | 4 => z/u^7
  | _ => 0

theorem scaled {u : ℝ} (hu : 0 < u) {X : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : u*c ≤ f)
    (h1 : |X 1| ≤ c) (h2 : |X 2| ≤ 2*c^3) (h3 : |X 3| ≤ 12*c^5)
    (h4 : |X 4| ≤ 120*c^7) : ∀ i, 1 ≤ i → i ≤ 4 → |X i| ≤ jet u i := by
  intro i hi hi'
  have hp := mul_nonneg hu.le hc
  interval_cases i
  · rw [jet,le_div_iff₀ hu]
    linarith only [hf,mul_le_mul_of_nonneg_left h1 hu.le]
  · rw [jet,le_div_iff₀ (by positivity),g]
    linarith only [pow_le_pow_left₀ hp hf 3,mul_le_mul_of_nonneg_right h2 (pow_nonneg hu.le 3)]
  · rw [jet,le_div_iff₀ (by positivity),h]
    linarith only [pow_le_pow_left₀ hp hf 5,mul_le_mul_of_nonneg_right h3 (pow_nonneg hu.le 5)]
  · rw [jet,le_div_iff₀ (by positivity),z]
    linarith only [pow_le_pow_left₀ hp hf 7,mul_le_mul_of_nonneg_right h4 (pow_nonneg hu.le 7)]

#print axioms add
#print axioms mul
#print axioms pow
#print axioms bound
#print axioms scaled
end
end Periodic.QuarticChain

