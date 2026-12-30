import CriticalNormalize
namespace Periodic.CriticalBits
open CriticalNormalize
noncomputable section
set_option maxHeartbeats 1100000
variable {A B : ℕ}

/-- Integer bit counts determine a tentative exponent, in the sign convention
    that divides a positive input by the power of two. -/
def guess (A B : ℕ) : ℤ := (A.size:ℤ) - B.size

def shifted (A B : ℕ) : ℝ := ((A:ℝ)/B) / (2:ℝ)^(guess A B)

def normalizer (A B : ℕ) : ℝ × ℤ :=
  if 1 ≤ shifted A B then (shifted A B, -guess A B)
  else (2*shifted A B, -guess A B + 1)

theorem magnitude (ha : 0 < A) : (A:ℝ) < 2^A.size ∧ (2:ℝ)^A.size ≤ 2*A := by
  have h := Nat.size_pos.mpr ha
  refine ⟨by exact_mod_cast Nat.lt_size_self A, ?_⟩
  have hh := Nat.lt_size.mp (by omega : A.size-1 < A.size)
  have he : (2:ℕ)^A.size = 2 * 2^(A.size-1) := by
    rw [← pow_succ', Nat.sub_add_cancel h]
  exact_mod_cast (he.le.trans (Nat.mul_le_mul_left 2 hh))

theorem shifted_bounds (ha : 0 < A) (hb : 0 < B) :
    1/2 ≤ shifted A B ∧ shifted A B < 2 := by
  obtain ⟨ha1,ha2⟩ := magnitude ha
  obtain ⟨hb1,hb2⟩ := magnitude hb
  unfold shifted guess
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  constructor
  · rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ha2 (Nat.cast_nonneg (α := ℝ) B),
      mul_le_mul_of_nonneg_left hb1.le (Nat.cast_nonneg (α := ℝ) A)]
  · rw [div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    field_simp
    linarith only [mul_lt_mul_of_pos_right ha1 (by positivity : 0 < (B:ℝ)),
      mul_le_mul_of_nonneg_left hb2 (Nat.cast_nonneg (α := ℝ) A)]

theorem normalize (ha : 0 < A) (hb : 0 < B) :
    normalizer A B = (normalized ((A:ℝ)/B), -exponent ((A:ℝ)/B)) := by
  obtain ⟨h1,h2⟩ := shifted_bounds ha hb
  unfold normalizer normalized
  split
  · rename_i h
    rw [unique ((A:ℝ)/B) (guess A B) h h2]
    rfl
  · rename_i h
    have he : ((A:ℝ)/B) / (2:ℝ)^(guess A B-1) = 2*shifted A B := by
      unfold shifted
      rw [zpow_sub₀ (by norm_num), zpow_one]
      field_simp
    have hz : exponent ((A:ℝ)/B) = guess A B - 1 := by
      apply unique
      · rw [he]; linarith
      · rw [he]; linarith
    rw [hz, he, neg_sub]
    congr 1
    omega

#print axioms magnitude
#print axioms shifted_bounds
#print axioms normalize
end
end Periodic.CriticalBits

