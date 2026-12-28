import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace Filter114.Norm

-- In the coefficient realization of H², low polynomial coefficients can be arbitrary.
theorem coordinate (u p : ℕ → ℝ) (n : ℕ) (b : ℝ) (hb : 0 < b)
    (off : p n = 0) (h : Summable (fun j => (u j - p j)^2))
    (budget : ∑' j, (u j - p j)^2 < b^2) : |u n| < b := by
  have hx := h.le_tsum n (fun j _ => sq_nonneg (u j - p j))
  simp only [off,sub_zero] at hx
  have ht : (u n)^2 < b^2 := lt_of_le_of_lt hx budget
  apply abs_lt.mpr
  constructor <;> nlinarith

theorem unique (x w c u p : ℕ → ℝ)
    (hp : ∀ n ≥ 229, 0 < w n)
    (id : ∀ n ≥ 229, u (n-2) = w n*x n - c n)
    (low : c 229 < -4400000000)
    (high : ∀ n ≥ 230, 4400000000 < c n)
    (off : ∀ j ≥ 227, p j = 0)
    (h : Summable (fun j => (u j - p j)^2))
    (budget : ∑' j, (u j - p j)^2 < (4400000000:ℝ)^2) :
    x 229 < 0 ∧ (∀ n ≥ 230, 0 < x n) ∧
    (∀ a : ℕ, (∀ n ≥ a, 0 < x n) → 230 ≤ a) := by
  have hu (n : ℕ) (hn : 229 ≤ n) : |w n*x n - c n| < 4400000000 := by
    rw [← id n hn]
    exact coordinate u p (n-2) _ (by norm_num) (off _ (by omega)) h budget
  have hl : x 229 < 0 := by
    by_contra! e
    linarith [(abs_lt.mp (hu 229 le_rfl)).2, mul_nonneg (hp 229 le_rfl).le e]
  refine ⟨hl, ?_, ?_⟩
  · intro n hn
    have he : 229 ≤ n := by omega
    by_contra! e
    linarith [(abs_lt.mp (hu n he)).1, high n hn, mul_nonpos_of_nonneg_of_nonpos (hp n he).le e]
  · intro a ha
    by_contra hle
    exact (not_lt_of_ge hl.le) (ha 229 (by omega))

#print axioms coordinate
#print axioms unique
end Filter114.Norm
