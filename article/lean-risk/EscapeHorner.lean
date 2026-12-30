import EscapeSeries
namespace Periodic.EscapeHorner
noncomputable section
open Real Periodic.EscapeSeries
set_option maxHeartbeats 1000000
variable {A H : ℤ} {x : ℝ}

/-- The integer assignment at index n+1, with upward rounding by negative floor. -/
def step (H A : ℤ) (n : ℕ) (z : ℤ) : ℤ := H - (-A*z / (((n:ℤ)+1)*H))

def roll (H A : ℤ) : ℕ → ℤ → ℤ
  | 0, z => z
  | n+1, z => roll H A n (step H A n z)

/-- Exact remainder for a single outward update, with arbitrary signed accumulator. -/
theorem remainder (A z : ℤ) (hH : 0 < H) (n : ℕ) :
    0 ≤ (step H A n z:ℝ)/H - (1 + (A/(H:ℝ))/(n+1)*(z/H)) ∧
    (step H A n z:ℝ)/H - (1 + (A/(H:ℝ))/(n+1)*(z/H)) < 1/H := by
  let d := ((n:ℤ)+1)*H
  have hd : 0 < d := by unfold d; positivity
  have ha : 0 ≤ d*(H-(-A*z/d)) - (d*H + A*z) := by
    linarith [Int.emod_add_mul_ediv (-A*z) d, Int.emod_nonneg (-A*z) hd.ne']
  have hb : d*(H-(-A*z/d)) - (d*H + A*z) < d := by
    linarith [Int.emod_add_mul_ediv (-A*z) d, Int.emod_lt_of_pos (-A*z) hd]
  have hc : 0 ≤ ((n:ℝ)+1)*H*(step H A n z:ℝ) - (((n:ℝ)+1)*H*H + A*z) := by
    exact_mod_cast ha
  have he : ((n:ℝ)+1)*H*(step H A n z:ℝ) - (((n:ℝ)+1)*H*H + A*z) < ((n:ℝ)+1)*H := by
    exact_mod_cast hb
  constructor <;> field_simp <;> linarith

theorem increment (x : ℝ) (n : ℕ) :
    partialSum x (n+1) = partialSum x n + x^n/(n.factorial:ℝ) :=
  Finset.sum_range_succ _ _

/-- The error of all descending integer updates is paid for by the finite
sum of the first n exponential weights. -/
theorem accumulate (hH : 0 < H) (hx : 0 ≤ x) (hA : (A:ℝ)/H = x) (n : ℕ) (z : ℤ) :
    expNear n x (z/H) ≤ (roll H A n z:ℝ)/H ∧
    (roll H A n z:ℝ)/H ≤ expNear n x (z/H) + partialSum x n * (1/H) := by
  induction n generalizing z with
  | zero => simp [roll, partialSum]
  | succ n ih =>
    rw [roll, expNear_succ, increment]
    obtain ⟨a,b⟩ := ih (step H A n z)
    obtain ⟨c,e⟩ := remainder A z hH n
    rw [hA] at c e
    have hp : 0 ≤ x^n/(n.factorial:ℝ) := by positivity
    have he := expNear_sub n x ((step H A n z:ℝ)/H) (1+x/(n+1)*(z/H))
    constructor
    · linarith only [a, he, mul_nonneg hp c]
    · linarith only [b, he, mul_le_mul_of_nonneg_left e.le hp]

theorem unit_value (n : ℕ) (x : ℝ) : expNear n x 1 = partialSum x (n+1) := by
  rw [increment]
  simp [expNear, partialSum]

theorem summed (hH : 0 < H) (hx : 0 ≤ x) (hA : (A:ℝ)/H = x) (n : ℕ) :
    partialSum x (n+1) ≤ (roll H A n H:ℝ)/H ∧
    (roll H A n H:ℝ)/H ≤ exp x * (1+1/H) := by
  obtain ⟨a,b⟩ := accumulate hH hx hA n H
  rw [div_self (by positivity : (H:ℝ) ≠ 0), unit_value] at a b
  refine ⟨a,?_⟩
  linarith [partial_le hx (n+1), mul_le_mul_of_nonneg_right (partial_le hx n)
    (by positivity : (0:ℝ) ≤ 1/H)]

#print axioms remainder
#print axioms increment
#print axioms accumulate
#print axioms unit_value
#print axioms summed
end
end Periodic.EscapeHorner
