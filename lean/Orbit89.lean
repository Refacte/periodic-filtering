import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter89.Orbit89
set_option maxHeartbeats 900000

theorem exchange {a b c d u v : ℝ} (ha : a + u ≤ b + v)
    (hb : d + v ≤ c + u) (h : b + c ≤ a + d) :
    a + u = b + v ∧ d + v = c + u := by
  constructor <;> linarith

theorem outerPartner (M : ℝ → ℝ) (L : ℝ)
    (least : ∀ x, M (M x) = x → L ≤ x)
    (rev : ∀ x y, M (M x) = x → M (M y) = y → x ≤ y → M y ≤ M x)
    (hL : M (M L) = L) (p : ℝ) (hp : M (M p) = p) : p ≤ M L := by
  have hq : M (M (M p)) = M p := congrArg M hp
  simpa only [hp] using rev L (M p) hL hq (least _ hq)

theorem backward (u : ℕ → ℝ) (θ B : ℝ) (ht : 0 ≤ θ)
    (step : ∀ j, u j ≤ θ * u (j+1) + (1-θ)*B) (n j : ℕ) :
    u j - B ≤ θ^n * (u (j+n) - B) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (ih (j+1)) ht
    rw [show j+1+n = j+n.succ by omega] at h
    rw [pow_succ]
    linarith only [h, step j]

theorem transfer {r : ℝ} (hr : r < 1) (a A B k : ℝ) :
    let d := ((1+r)*B+2*r*A^2)/(1-r)
    let ρ := (1+r)/(1-r)
    ((a-r*a)*(ρ*k) = (a+r*a)*k) ∧
    ((a+r*a)*B+2*r*a*A^2 = (a-r*a)*d) ∧
    (2*(d+A^2) = ρ*(2*(B+A^2))) := by
  intro d ρ
  have H : 0 < 1-r := by linarith
  unfold d ρ
  constructor
  · field_simp
  constructor <;> field_simp
  ring

theorem inverseCubic (A B x : ℝ) :
    let u := A+B*x
    let y := -x+u*x^2
    (-y)+A*y^2-(B+2*A^2)*y^3-x =
      x^4*(A*(u^2-2*B)-(B+2*A^2)*u*(3-3*x*u+x^2*u^2)) := by
  intro u y
  unfold y u
  ring

theorem centerChange (A D x : ℝ) :
    let y := -x+A*x^2+D*x^3
    y-A/2*y^2 + (x-A/2*x^2) - (D+A^2)*x^3 =
      -A/2*x^4*((A+D*x)^2-2*D) := by
  intro y
  unfold y
  ring

theorem liftCoefficient (a b c : ℝ) (hb : b = a+c) (p q : ℝ) :
    b*p + c*(-p+p) = b*p ∧
    b*q + c*(-q-q) = (a-c)*q := by
  rw [hb]
  constructor <;> ring

theorem cancelEven (k d g b c x u : ℝ) :
    let F := fun t : ℝ => -k*d*t+g*t^3+b*d*t^2+c*t^4
    F (-x+u)-F x = 2*k*d*x-2*g*x^3
      + u*(-k*d+g*(3*x^2-3*x*u+u^2)
        + b*d*(u-2*x)+c*(-4*x^3+6*x^2*u-4*x*u^2+u^3)) := by
  intro F
  unfold F
  ring

theorem fifthStep (G E x u : ℝ) :
    let F := fun t : ℝ => G/2*t^3+E*t^5
    F (-x+u)-F x = -G*x^3+(3*G^2/4-2*E)*x^5
      + 3*G/2*x^2*(u-G/2*x^3)
      + G/2*u^2*(u-3*x)
      + E*u*(5*x^4-10*x^3*u+10*x^2*u^2-5*x*u^3+u^4) := by
  intro F
  unfold F
  ring

theorem reciprocal (u : ℝ) (hu : 1+u ≠ 0) :
    1/(1+u)^2 - (1-2*u+3*u^2) = -(4+3*u)*u^3/(1+u)^2 := by
  field_simp
  ring

theorem logFactor (G E : ℝ) :
    3*G^2-2*(3*G^2/4-2*E) = 3*G^2/2+4*E := by ring


theorem pivotLower {l m a c p : ℝ} (hp : 0 < p) (hl : 0 ≤ l) (hm : m ≤ p)
    (hdet : c*a ≤ m*l) (r : ℝ) : r ≤ l+r-a*c/p := by
  have h : a*c/p ≤ l := by
    rw [div_le_iff₀ hp]
    linarith only [hdet, mul_le_mul_of_nonneg_right hm hl]
  linarith

theorem pivotBarrier {A B C p c : ℝ}
    (hp : 0 < p) (hb : A+C ≤ B) :
    let P := B-c*A/p
    A/p*(p-c) ≤ P-C := by
  intro P
  unfold P
  have h : A/p*(p-c) = A-c*A/p := by field_simp
  rw [h]
  linarith

theorem forcingGain {u r x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hu : u ≤ 0) (hr : r*x ≤ y) (F : ℝ) :
    u/x + F/y ≤ (F+r*u)/y := by
  rw [add_div,add_comm (F/y)]
  apply add_le_add_left
  rw [div_le_div_iff₀ hx hy]
  linarith only [mul_le_mul_of_nonpos_right hr hu]

theorem cubicDeficit {A B C z G e : ℝ}
    (h : A+B*(-1+3*G*z^2/2)+C*(1-3*G*z^2)=e) :
    B-A-C = 3*G/2*(B-2*C)*z^2-e := by
  linarith only [h]

#print axioms pivotLower
#print axioms pivotBarrier
#print axioms forcingGain
#print axioms cubicDeficit

#print axioms exchange
#print axioms outerPartner
#print axioms backward
#print axioms transfer
#print axioms inverseCubic
#print axioms centerChange
#print axioms liftCoefficient
#print axioms cancelEven
#print axioms fifthStep
#print axioms reciprocal
#print axioms logFactor

end Filter89.Orbit89
end
