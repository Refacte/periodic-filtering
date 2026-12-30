import BiasMinimax
namespace Periodic.BiasEnergy
open Finset
noncomputable section
set_option maxHeartbeats 1700000
variable {n : ℕ} {p q t : ℝ} {a b c : ℕ → ℝ}
open BiasPrior BiasMinimax

def charge (p q x y : ℝ) := (x-y)^2 / (p*x+q*y)

/-- The left and right boundary contributions simplify to a 0 / q and a n / p. -/
def energy (n : ℕ) (p q : ℝ) (a : ℕ → ℝ) :=
  a 0/q + a n/p + ∑ j ∈ range n, charge p q (a j) (a (j+1))

theorem scalar (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : y*q*z = x*p*(1-z)) :
    x*p*(1-z)^2 + y*q*z^2 =
    p*q*(q*x+p*y) - (p*q)^2 * charge p q x y := by
  unfold charge
  by_cases h : p*x+q*y = 0
  · have a : x = 0 := (mul_eq_zero.mp
      (show p*x = 0 by linarith [mul_nonneg hp.le hx,mul_nonneg hq.le hy])).resolve_left hp.ne'
    have b : y = 0 := (mul_eq_zero.mp
      (show q*y = 0 by linarith [mul_nonneg hp.le hx,mul_nonneg hq.le hy])).resolve_left hq.ne'
    simp [a,b]
  · rw [← mul_div_assoc, eq_sub_iff_add_eq, add_comm (x*p*(1-z)^2 + y*q*z^2), ← eq_sub_iff_add_eq, div_eq_iff h]
    have g : (y*q*z - x*p*(1-z))^2 = 0 := by simp [hb]
    rw [show q = 1-p by linarith] at g ⊢
    linarith only [g]

theorem regroup (h0 : b 0 = 0) (hn : b (n+1) = 1) (a : ℕ → ℝ) :
    avg n a (risk p q b) =
    ∑ j ∈ range n, (a j*p*(1-b (j+1))^2 + a (j+1)*q*(b (j+1))^2) := by
  calc
    _ = ∑ j ∈ range (n+1), (a j*p*(1-b (j+1))^2 + a j*q*(b j)^2) := by
      apply sum_congr rfl
      intro j _
      unfold risk
      ring
    _ = _ := by
      rw [sum_add_distrib,sum_range_succ,sum_range_succ' (fun j => a j*q*(b j)^2),
        sum_add_distrib]
      simp [hn,h0]

theorem identity (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (ha : law n a)
    (h0 : b 0 = 0) (hn : b (n+1) = 1) (h : balance n p q a b) :
    avg n a (risk p q b) = p*q - (p*q)^2 * energy n p q a := by
  rw [regroup h0 hn]
  have e₀ := ha.2
  have e₁ := ha.2
  rw [sum_range_succ] at e₀
  rw [sum_range_succ'] at e₁
  have x := eq_sub_of_add_eq e₀
  have y := eq_sub_of_add_eq e₁
  calc
    _ = ∑ j ∈ range n, (p*q*(q*a j+p*a (j+1)) -
        (p*q)^2 * charge p q (a j) (a (j+1))) := by
      apply sum_congr rfl
      intro j hj
      have u := mem_range.mp hj
      exact scalar hp hq hs (ha.1 j u.le) (ha.1 (j+1) u) (h j u)
    _ = _ := by
      rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,
        ← mul_sum,← mul_sum,x,y,energy]
      have e : (p*q)^2 * (a 0/q + a n/p) = p*q*(p*a 0 + q*a n) := by
        field_simp
      rw [mul_add ((p*q)^2),e]
      linarith only [congrArg (fun u => p*q*u) hs]

#print axioms scalar
#print axioms regroup
#print axioms identity
end
end Periodic.BiasEnergy
