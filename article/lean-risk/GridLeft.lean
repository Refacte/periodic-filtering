import GridForward
namespace Periodic.GridLeft
open GridForward
noncomputable section
set_option maxHeartbeats 1000000

/-- The signed integer state of the forward loop, in units of 2^(-P). -/
def units (P V : ℕ) : ℕ → ℤ
  | 0 => -(2^P)
  | n+1 => units P V n + (units P V n * units P V n + V*2^P) / (2*2^P)

def value (P V n : ℕ) : ℝ := (units P V n : ℝ) / 2^P

theorem increment (P V n : ℕ) :
    value P V (n+1) = value P V n +
      (⌊((value P V n)^2+(V:ℝ)/2^P)/2 * 2^P⌋ : ℝ) / 2^P := by
  have h := Int.mul_cast_floor_div_cancel_of_pos (by positivity : (0:ℤ) < 2*2^P)
    (((value P V n)^2+(V:ℝ)/2^P)/2 * 2^P)
  have he : ((value P V n)^2+(V:ℝ)/2^P)/2 * 2^P * ((2*2^P : ℤ) : ℝ) =
      ((units P V n * units P V n + V*2^P : ℤ) : ℝ) := by
    unfold value
    push_cast
    field_simp
  rw [he, Int.floor_intCast] at h
  rw [← h]
  unfold value
  rw [units, Int.cast_add, add_div]

theorem rounding (P V n : ℕ) :
    F ((V:ℝ)/2^P) (value P V n) - 1/2^P ≤ value P V (n+1) ∧ value P V (n+1) ≤ F ((V:ℝ)/2^P) (value P V n) := by
  have hh : 0 < (2:ℝ)^P := by positivity
  let y := ((value P V n)^2+(V:ℝ)/2^P)/2 * 2^P
  have low : y-1 ≤ (⌊y⌋ : ℝ) := by linarith [Int.lt_floor_add_one y]
  have high := Int.floor_le y
  rw [increment, F]
  unfold y at low high
  constructor
  · rw [add_sub_assoc]
    apply add_le_add le_rfl
    rw [le_div_iff₀ hh, sub_mul, div_mul_cancel₀ _ hh.ne']
    exact low
  · exact add_le_add le_rfl ((div_le_iff₀ hh).mpr high)


theorem chain {n P V : ℕ} {y : ℕ → ℝ}
    (h : y 0 = -1) (hz : ∀ i < n, y i ≤ 0)
    (he : ∀ i < n, y (i+1) = F ((V:ℝ)/2^P) (y i)) :
    -1 ≤ value P V n ∧ value P V n ≤ y n ∧ y n - value P V n ≤ n*(1/2^P) := by
  apply GridForward.end_error (x := value P V) _ h hz he _
    (fun i _ => (rounding P V i).1) (fun i _ => (rounding P V i).2)
  · unfold value
    rw [units]
    push_cast
    field_simp
  · intro i _
    rw [increment]
    apply le_add_of_nonneg_right
    apply div_nonneg _ (by positivity)
    exact_mod_cast Int.floor_nonneg.mpr (by positivity :
      0 ≤ ((value P V i)^2+(V:ℝ)/2^P)/2 * 2^P)

#print axioms increment
#print axioms rounding
#print axioms chain
end
end Periodic.GridLeft
