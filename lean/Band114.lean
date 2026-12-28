import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Filter114.Band

theorem reject234 (x f g : ℝ) (sep : 19*g < f)
    (lo : (9/10)*(f+g) ≥ f-g-x) : 0 < x := by linarith

-- x is the sequence with parity already removed. Only one-sided errors enter.
theorem conditional (x f g : ℕ → ℝ) (gp : ∀ n ≥ 229, 0 < g n)
    (left : f 229 < 0.821*g 229)
    (right : 1.891*g 230 < f 230)
    (ratio : ∀ j ≥ 230, 2*(f j/g j) ≤ f (j+1)/g (j+1))
    (past : x 229 - (f 229 - g 229) ≤ 0.09*(f 229 + g 229))
    (initial : f 230 - g 230 - x 230 ≤ 0.30*(f 230 + g 230))
    (next : f 231 - g 231 - x 231 ≤ 0.55*(f 231 + g 231))
    (later : ∀ n ≥ 232, f n - g n - x n ≤ 0.75*(f n + g n)) :
    x 229 < 0 ∧ (∀ n ≥ 230, 0 < x n) ∧
      (∀ m : ℕ, (∀ n ≥ m, 0 < x n) → 230 ≤ m) := by
  have he : x 229 < 0 := by linarith [gp 229 le_rfl]
  have b0 : 1.891 < f 230/g 230 := (lt_div_iff₀ (gp 230 (by omega))).mpr right
  have b1 : 3.782 < f 231/g 231 := by linarith [ratio 230 le_rfl]
  have b2 : 7.564 < f 232/g 232 := by linarith [ratio 231 (by omega)]
  refine ⟨he, ?_, ?_⟩
  · intro n hn
    by_cases e : n=230
    · subst n
      linarith [gp 230 (by omega)]
    by_cases e' : n=231
    · subst n
      linarith [(lt_div_iff₀ (gp 231 (by omega))).mp b1, gp 231 (by omega)]
    have h : 232 ≤ n := by omega
    have bd : 7.564 < f n / g n := by
      clear hn e e'
      induction n,h using Nat.le_induction with
      | base => exact b2
      | succ j hj ih => linarith [ratio j (by omega)]
    have hg := gp n (by omega)
    linarith [(lt_div_iff₀ hg).mp bd, later n h]
  · intro m hm
    by_contra hh
    exact (not_lt_of_ge he.le) (hm 229 (by omega))
#print axioms reject234
#print axioms conditional
end Filter114.Band
