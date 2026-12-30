import DividedColumn
namespace Periodic.DividedSlot
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedColumn

abbrev Index := ℕ × ℕ
def wt (a : Index) := a.1 + 2*a.2
def power (a : Index) (x v : ℝ) := x^a.1 * v^a.2
def dest (a : Index) (s h : ℕ) : Index := (a.1-s + 2*(s-h), a.2+h)
def coeff (a : Index) (s h : ℕ) : ℝ :=
  (a.1.choose s : ℝ) / (s+1:ℝ) * (s.choose h : ℝ) / 2^s

theorem degree {a : Index} {s h : ℕ} (hs : s ≤ a.1) (hh : h ≤ s) :
    wt (dest a s h) = wt a + s := by
  simp only [wt,dest]
  omega

theorem nonneg (a : Index) (s h : ℕ) : 0 ≤ coeff a s h := by
  unfold coeff
  positivity

theorem split (a : Index) (s : ℕ) (x v : ℝ) :
    ∑ h ∈ range (s+1), coeff a s h * power (dest a s h) x v =
    entry a.1 s x ((x^2+v)/2) * v^a.2 := by
  unfold entry
  rw [div_pow, add_comm (x^2) v, add_pow, div_eq_mul_inv _ ((2:ℝ)^s), sum_mul, mul_sum, sum_mul]
  apply sum_congr rfl
  intro h _
  simp only [coeff, power, dest, pow_add, pow_mul]
  ring

theorem mass (a : Index) (s : ℕ) (r : ℝ) :
    ∑ h ∈ range (s+1), coeff a s h * r^wt (dest a s h) =
    entry a.1 s r ((r^2+r^2)/2) * (r^2)^a.2 := by
  rw [← split]
  apply sum_congr rfl
  intro h _
  simp [power, wt, pow_add, pow_mul]

#print axioms degree
#print axioms nonneg
#print axioms split
#print axioms mass
end
end Periodic.DividedSlot
