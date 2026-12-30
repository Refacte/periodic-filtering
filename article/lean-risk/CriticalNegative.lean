import CriticalChains
namespace Periodic.CriticalNegative
open CriticalChains
noncomputable section
set_option maxHeartbeats 1000000

/-- The signed integer state of the forward loop, in units of 2^(-P). -/
def units (P : ℕ) : ℕ → ℤ
  | 0 => -(2^P)
  | n+1 => units P n + units P n * units P n / (2*2^P)

def value (P n : ℕ) : ℝ := (units P n : ℝ) / 2^P

theorem increment (P n : ℕ) :
    value P (n+1) = value P n +
      (⌊(value P n)^2/2 * 2^P⌋ : ℝ) / 2^P := by
  have h := Int.mul_cast_floor_div_cancel_of_pos (by positivity : (0:ℤ) < 2*2^P)
    ((value P n)^2/2 * 2^P)
  have he : (value P n)^2/2 * 2^P * ((2*2^P : ℤ) : ℝ) =
      ((units P n * units P n : ℤ) : ℝ) := by
    unfold value
    push_cast
    field_simp
  rw [he, Int.floor_intCast] at h
  rw [← h]
  unfold value
  rw [units, Int.cast_add, add_div]

theorem rounding (P n : ℕ) :
    F (value P n) - 1/2^P ≤ value P (n+1) ∧ value P (n+1) ≤ F (value P n) := by
  have hh : 0 < (2:ℝ)^P := by positivity
  let y := (value P n)^2/2 * 2^P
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

theorem nonexpansive {x y : ℝ} (hl : -1 ≤ x) (h : x ≤ y) (hr : y ≤ 0) :
    F x ≤ F y ∧ F y - F x ≤ y-x := by
  have hm : 0 ≤ y-x := by linarith
  unfold F
  constructor
  · nlinarith [mul_nonneg hm (show 0 ≤ 2+x+y by linarith)]
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hm (show x+y ≤ 0 by linarith)]

theorem forward (P n : ℕ) :
    -1 ≤ value P n ∧ value P n ≤ a n ∧ a n - value P n ≤ n*(1/(2:ℝ)^P) := by
  induction n with
  | zero =>
    have he : value P 0 = -1 := by
      unfold value
      rw [units]
      push_cast
      field_simp
    rw [he, a]
    simp
  | succ n ih =>
    obtain ⟨hl,hu,hd⟩ := ih
    obtain ⟨h1,h2⟩ := nonexpansive hl hu (left n).2.le
    obtain ⟨h3,h4⟩ := rounding P n
    rw [a, Nat.cast_succ]
    refine ⟨?_, h4.trans h1, ?_⟩
    · rw [increment]
      apply hl.trans
      apply le_add_of_nonneg_right
      apply div_nonneg _ (by positivity)
      exact_mod_cast Int.floor_nonneg.mpr (by positivity : 0 ≤ (value P n)^2/2 * 2^P)
    · linarith only [hd,h2,h3]

#print axioms increment
#print axioms rounding
#print axioms nonexpansive
#print axioms forward
end
end Periodic.CriticalNegative

