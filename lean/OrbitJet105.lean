import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Filter105.OrbitJet105
set_option maxHeartbeats 2000000

theorem chartScale (l t h b : ℝ) (ht : t ≠ 0) (hh : h ≠ 0)
    (h1 : l^2=b/(h*t)) : h*t*l^2=b := by rw [h1]; field_simp

theorem axisAndFold (u x c p b : ℝ) (h : x = c+(p-c)*u+u*(u-1)*b) :
    (u=0 → x=c) ∧ (u=1 → x=p) := by
  constructor <;> intro hu <;> rw [h,hu] <;> ring

theorem scaledStep (q h v d : ℝ) (h1 : q+h ≠ 0)
    (h2 : d=1+(q+h)*v) : (d-1)/(q+h)=v := by
  rw [h2]; field_simp; ring

theorem nestedShift (f g p : ℝ) (k : ℕ)
    (h : |f-g| ≤ p^(k+1)) : |f-g| ≤ p*p^k := by rwa [mul_comm, ← pow_succ]

theorem gainStep (x : ℝ) (h : 0 < x) :
    1+7/x ≤ (1+1/x)^7 := by
  have z : 0 ≤ 1/x := by positivity
  have h₁ : 1+7/x = 1+7*(1/x) := by ring
  rw [h₁]
  generalize 1/x = y at *
  have k : ∀ n : ℕ, 1+(n:ℝ)*y ≤ (1+y)^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih z, show 0 ≤ (n:ℝ)*y^2 by positivity]
  simpa using k 7

theorem terminalProduct (r a b : ℝ) (n : ℕ) (h : 0 ≤ r)
    (hp : r*a ≤ b) (ha : 0 ≤ a) :
    r^n*a^n ≤ b^n := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg h ha) hp n

theorem exponentialBall (d c r q : ℝ)
    (h : r ≤ (1-q)*c) (hq : 0 ≤ q) (he : d ≤ c) :
    r + q*d ≤ c := by nlinarith

theorem fixedGauge (b m l t : ℝ) :
    l+b*t-m/2-(b-1/2)*t=l+t/2-m/2 := by ring

#print axioms chartScale
#print axioms axisAndFold
#print axioms scaledStep
#print axioms nestedShift
#print axioms gainStep
#print axioms terminalProduct
#print axioms exponentialBall
#print axioms fixedGauge

end Filter105.OrbitJet105
end
