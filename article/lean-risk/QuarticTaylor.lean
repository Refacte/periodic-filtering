import QuarticLoss
import Mathlib.Analysis.Calculus.Taylor
namespace Periodic.QuarticTaylor
open QuarticRows QuarticMass Set
noncomputable section
set_option maxHeartbeats 1200000
variable {v u C : ℝ}

def loss (Y : ℝ → ℝ) (n j : ℕ) (v : ℝ) :=
  (Y v - taylorWithinEval Y n (uIcc 0 v) 0 v)*v^j

theorem lagrange {Y : ℝ → ℝ} {n j : ℕ} (hv : 0 < v) (hn : n+1+j=4)
    (hf : ContDiffOn ℝ (n+1) Y (uIcc 0 v))
    (hb : ∀ x ∈ uIoo 0 v, |iteratedDeriv (n+1) Y x| ≤ C) :
    |loss Y n j v| ≤ C*v^4/(n+1).factorial := by
  obtain ⟨x,hx,h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hv.ne hf
  rw [loss,h,sub_zero,abs_mul,abs_div,abs_mul,abs_pow,abs_pow,abs_of_pos hv,Nat.abs_cast]
  calc
    _ = |iteratedDeriv (n+1) Y x| * v^4/(n+1).factorial := by
      rw [← hn,pow_add]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb x hx) (by positivity)) (by positivity)

def bound1 := f*D 3 1
def bound2 := g*D 2 1 + f^2*D 2 2
def bound3 := h*D 1 1 + 3*f*g*D 1 2 + f^3*D 1 3
def bound4 := z*D 0 1 + (4*f*h+3*g^2)*D 0 2 + 6*f^2*g*D 0 3 + f^4*D 0 4

def total (Y : ℕ → ℝ → ℝ) (v : ℝ) :=
  loss (Y 3) 0 3 v + loss (Y 2) 1 2 v + loss (Y 1) 2 1 v + loss (Y 0) 3 0 v

theorem retained_loss {Y : ℕ → ℝ → ℝ} (hv : 0 < v)
    (hf : ∀ j ≤ 3, ContDiffOn ℝ (↑(3-j:ℕ)+1) (Y j) (uIcc 0 v))
    (h1 : ∀ x ∈ uIoo 0 v, |iteratedDeriv 1 (Y 3) x| ≤ bound1*weight u)
    (h2 : ∀ x ∈ uIoo 0 v, |iteratedDeriv 2 (Y 2) x| ≤ bound2*weight u)
    (h3 : ∀ x ∈ uIoo 0 v, |iteratedDeriv 3 (Y 1) x| ≤ bound3*weight u)
    (h4 : ∀ x ∈ uIoo 0 v, |iteratedDeriv 4 (Y 0) x| ≤ bound4*weight u) :
    |total Y v| ≤ R4*weight u*v^4 := by
  have a := lagrange hv (by decide : 0+1+3=4) (hf 3 (by decide)) h1
  have b := lagrange hv (by decide : 1+1+2=4) (hf 2 (by decide)) h2
  have c := lagrange hv (by decide : 2+1+1=4) (hf 1 (by decide)) h3
  have d := lagrange hv (by decide : 3+1+0=4) (hf 0 (by decide)) h4
  norm_num [Nat.factorial] at a b c d
  have he : R4 = bound1 + bound2/2 + bound3/6 + bound4/24 := rfl
  rw [he,total]
  linarith only [a,b,c,d,abs_add_le (loss (Y 3) 0 3 v) (loss (Y 2) 1 2 v),
    abs_add_le (loss (Y 3) 0 3 v + loss (Y 2) 1 2 v) (loss (Y 1) 2 1 v),
    abs_add_le (loss (Y 3) 0 3 v + loss (Y 2) 1 2 v + loss (Y 1) 2 1 v) (loss (Y 0) 3 0 v)]

#print axioms lagrange
#print axioms retained_loss
end
end Periodic.QuarticTaylor

