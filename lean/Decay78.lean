import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Filter78.Decay
set_option maxHeartbeats 500000

theorem combine {P Q E R C t a b : ℝ}
    (hc : 0 ≤ C) (h : E ≤ P-Q+a)
    (hp : Q-R ≤ C*E+b) (hs : C*a+b ≤ t) :
    (1+C)*(Q-R-t) ≤ C*(P-R-t) := by
  nlinarith [mul_le_mul_of_nonneg_left h hc]

theorem iterate (f : ℕ → ℝ) {q R A B : ℝ} (hq : 0 ≤ q)
    (h0 : f 0 - R ≤ B)
    (h : ∀ i, f (i+1)-R-A ≤ q*(f i-R-A)) (ha : 0 ≤ A)
    (n : ℕ) : f n-R ≤ A+q^n*B := by
  induction n with
  | zero => rw [pow_zero]; linarith
  | succ n ih =>
    rw [pow_succ]
    nlinarith [h n,mul_le_mul_of_nonneg_left ih hq]

theorem threshold {A B L U E F G : ℝ} (hp : 0 < G)
    (hu : E ≤ U-L) (hf : A-B+G ≤ F)
    (ha : U-A ≤ G/16) (hb : B-L ≤ G/4) :
    E ≤ U-L ∧ U-L < F := by constructor <;> linarith

theorem compare {A B C F G : ℝ} (ha : A-B ≤ G/32)
    (hb : C ≤ A+G/16) (hf : B+G ≤ F)
    (hp : 0 < G) : C < F := by linarith

theorem twoCells {a b c d e s t r : ℝ}
    (h₁ : a+b ≤ c) (h₂ : c+d+e ≤ s+t) (hr : 0 ≤ r)
    (h₃ : 0 ≤ e) : a+b+d ≤ s+t+r := by linarith

#print axioms combine
#print axioms iterate
#print axioms threshold
#print axioms compare
#print axioms twoCells
end Filter78.Decay
end
