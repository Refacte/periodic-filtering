import QuarticMass
namespace Periodic.QuarticRows
noncomputable section
set_option maxHeartbeats 1400000

/-- Upward decimal allowances for the coefficient sums, including the
    omitted-weight allowance. The comparison with the analytic coefficients
    is a separate input to the estimate. -/
def D : ℕ → ℕ → ℝ
  | 0, 0 => 0.0000000050714
  | 0, 1 => 0.00000012057
  | 0, 2 => 0.0000027566
  | 0, 3 => 0.000060512
  | 0, 4 => 0.00127351
  | 1, 0 => 0.00000003905
  | 1, 1 => 0.00000084637
  | 1, 2 => 0.000017597
  | 1, 3 => 0.00035047
  | 2, 0 => 0.00000017275
  | 2, 1 => 0.000003352
  | 2, 2 => 0.000062121
  | 3, 0 => 0.00000044528
  | 3, 1 => 0.0000076435
  | _, _ => 0

def A : ℝ := 0.0000086
def B : ℝ := 0.000000004
def M : ℝ := 0.000556
def f : ℝ := 1.3
def g := 2*f^3
def h := 12*f^5
def z := 120*f^7
def R1 := D 1 0 + f*D 0 1
def R2 := D 2 0 + f*D 1 1 + (g*D 0 1 + f^2*D 0 2)/2
def R3 := D 3 0 + f*D 2 1 + (g*D 1 1 + f^2*D 1 2)/2 +
    (h*D 0 1 + 3*f*g*D 0 2 + f^3*D 0 3)/6
def R4 := f*D 3 1 + (g*D 2 1 + f^2*D 2 2)/2 +
    (h*D 1 1 + 3*f*g*D 1 2 + f^3*D 1 3)/6 +
    (z*D 0 1 + (4*f*h+3*g^2)*D 0 2 + 6*f^2*g*D 0 3 + f^4*D 0 4)/24
def Rc := 81*D 0 0 + 27*R1 + 9*R2 + 3*R3

theorem nonneg : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ M := by norm_num [A,B,M]

theorem layers : 0 ≤ D 0 0 ∧ 0 ≤ R1 ∧ 0 ≤ R2 ∧ 0 ≤ R3 := by
  norm_num [D,R1,R2,R3,f,g,h]

theorem retained : R4 ≤ M := by norm_num [R4,M,D,z,h,g,f]

theorem omitted : Rc ≤ M := by norm_num [Rc,M,D,R1,R2,R3,h,g,f]

theorem aggregate : A+2*B+M*QuarticMass.budget < 0.00014 := by
  apply lt_of_le_of_lt (add_le_add_right
    (mul_le_mul_of_nonneg_left QuarticMass.budget_lt.le nonneg.2.2) _)
  norm_num [A,B,M]

theorem allowance_low : 12*65^4*(1/QuarticMass.d)^10*(4*QuarticMass.d/3)^65 <
    (1:ℝ)/10^12 := by norm_num [QuarticMass.d]
theorem allowance_high : 12*3^10*(4/9:ℝ)^65 < (1:ℝ)/10^12 := by norm_num

#print axioms nonneg
#print axioms layers
#print axioms retained
#print axioms omitted
#print axioms aggregate
#print axioms allowance_low
#print axioms allowance_high
end
end Periodic.QuarticRows

