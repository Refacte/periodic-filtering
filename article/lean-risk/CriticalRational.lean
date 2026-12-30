import CriticalProgram
namespace Periodic.CriticalRational
open CriticalGridSize CriticalReverse CriticalPrecision CriticalRoot CriticalLog
noncomputable section
set_option maxHeartbeats 1200000

/-- The initial two ceilings evaluated on rationals, followed by the same
    integer Horner recurrence as in the exponential bound. -/
def seed (t : ℚ) (P : ℕ) : ℕ :=
  let A : ℤ := ⌈(2^(k P)*t)*2^P⌉
  let K := max P (8*⌈(A:ℚ)/2^P⌉₊)
  2*(EscapeHorner.roll (2^P) A K (2^P) + 1).toNat

def right (t : ℚ) (P M : ℕ) : ℤ :=
  (steps (2^P) (seed t P) (k P+2+M) : ℤ) - 2^P

/-- All inputs and intermediate values in this center use rationals,
    integers or natural numbers. -/
def center (t : ℚ) (d : ℕ) : ℚ :=
  let m := order d
  let M := 32*m
  let P := precision d M
  CriticalProgram.dyadic d (CriticalProgram.amount m M P
    (CriticalNegative.units P M) (right t P M))

theorem ceiling (z : ℚ) : ⌈(z:ℝ)⌉ = ⌈z⌉ := by
  apply Int.ceil_eq_iff.mpr
  exact_mod_cast Int.ceil_eq_iff.mp (rfl : ⌈z⌉ = ⌈z⌉)

theorem natural (z : ℚ) : ⌈(z:ℝ)⌉₊ = ⌈z⌉₊ := by
  apply le_antisymm
  · apply Nat.ceil_le.mpr
    exact_mod_cast Nat.le_ceil z
  · apply Nat.ceil_le.mpr
    exact_mod_cast Nat.le_ceil (z:ℝ)

theorem argument (A : ℤ) (P : ℕ) : ⌈(A:ℝ)/2^P⌉₊ = ⌈(A:ℚ)/2^P⌉₊ := by
  have h := natural ((A:ℚ)/2^P)
  push_cast at h
  exact h

theorem seed_eq (t : ℚ) (P : ℕ) : seed t P = CriticalStart.seed t P := by
  have h := ceiling ((2^(k P)*t)*2^P)
  push_cast at h
  dsimp only [seed, CriticalStart.seed, EscapeExp.numerator, EscapeExp.degree,
    EscapeExp.argument, EscapeExp.initial]
  rw [h, argument]

theorem right_eq (t : ℚ) (P M : ℕ) : right t P M = CriticalPositive.units t P M := by
  rw [right, seed_eq]
  rfl

theorem center_eq (t : ℚ) (d : ℕ) : center t d = CriticalProgram.center t d := by
  dsimp only [center, CriticalProgram.center]
  rw [right_eq]

theorem enclosure {t : ℚ} {d : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 2) (hd : 4 ≤ d) :
    ((center t d - 1/2^d : ℚ):ℝ) ≤ phase (r t) ∧
    phase (r t) ≤ ((center t d + 1/2^d : ℚ):ℝ) := by
  rw [center_eq]
  exact CriticalProgram.enclosure (by exact_mod_cast ht) (by exact_mod_cast ht') hd

#print axioms ceiling
#print axioms natural
#print axioms argument
#print axioms seed_eq
#print axioms right_eq
#print axioms center_eq
#print axioms enclosure
end
end Periodic.CriticalRational

