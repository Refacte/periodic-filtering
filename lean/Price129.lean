import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Filter129.Price

theorem mid (a b c : ℝ) (h : b^2 ≤ a*c) (hp : 0 ≤ a) (hq : 0 ≤ c) :
    b-a ≤ c-b := by
  nlinarith [sq_nonneg (a-c)]

theorem ray (p : ℕ → ℝ) (d : ℝ) (n : ℕ)
    (h : ∀ i < n, p (i+1)-p i ≤ p (i+2)-p (i+1))
    (h0 : d ≤ p 1-p 0) : d ≤ p (n+1)-p n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact (ih (fun i hi => h i (by omega))).trans (h n (by omega))

theorem separation (p : ℕ → ℝ) (d : ℝ) (n : ℕ)
    (h : ∀ i < n, p (i+1)-p i ≤ p (i+2)-p (i+1))
    (h0 : d ≤ p 1-p 0) : p 0+((n:ℝ)+1)*d ≤ p (n+1) := by
  induction n with
  | zero => simpa using (show p 0+d ≤ p 1 by linarith)
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [ih (fun i hi => h i (by omega)),ray p d (n+1) h h0]

theorem paid (p : ℕ → ℝ) (n : ℕ) (u v : ℝ)
    (h : ∀ i < n, p (i+1)-p i ≤ p (i+2)-p (i+1))
    (h0 : 140849/10^113 ≤ p 1-p 0)
    (hx : u ≤ p 0+1/10^115)
    (hy : p (n+1)-1/10^115 ≤ v) : u+140/10^110 < v := by
  have he := separation p _ n h h0
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  norm_num at hx hy he ⊢
  linarith only [hx,hy,he,hn]

theorem poisson (x e : ℝ) (hx : 0 ≤ x) (h : x ≤ -(99/100)+e) :
    (16/6)*x < e^2 := by
  have h0 : (x+99/100)^2 ≤ e^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  nlinarith [sq_nonneg (x-103/300)]

theorem mass (a b t : ℝ) (ha : a < 664224/1000000)
    (hb : b ≤ 16788/100000) (ht : |t| ≤ a+2*b) : -1 < t := by
  linarith [(abs_le.mp ht).1]

#print axioms mid
#print axioms ray
#print axioms separation
#print axioms paid
#print axioms poisson
#print axioms mass
end Filter129.Price
