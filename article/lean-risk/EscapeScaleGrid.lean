import EscapeExp
import EscapeHorizon
import Mathlib.Data.Nat.Size
namespace Periodic.EscapeScaleGrid
noncomputable section
open Real Periodic.EscapeExp Periodic.EscapeLimit
set_option maxHeartbeats 1000000
variable {s D : ℕ} {W T : ℝ}

/-- Grid and upper endpoint of the ordinary-size output branch. -/
def precision (D s : ℕ) : ℕ := D + 2*(s+2).size
def head (T : ℝ) : ℕ := 2 + 2*⌈2*T⌉₊

theorem precision_ge (D s : ℕ) : D ≤ precision D s := Nat.le_add_right _ _

theorem radius (hs : 0 < s) (hw : 0 < W) (ht : G W = T)
    (hD : 7 ≤ D) (ha : (D:ℝ) ≤ 2^s*T) :
    mesh (precision D s) ≤ mesh D * W := by
  have hh : (7:ℝ) ≤ D := by exact_mod_cast hD
  have he : log 5 < 2^s * G W := by
    rw [ht]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have hl := EscapeHorizon.lower hw.le hs he
  have hb : (s:ℝ) ≤ 2^((s+2).size) := by
    exact_mod_cast (show s ≤ 2^((s+2).size) by have := Nat.lt_size_self (s+2); omega)
  unfold mesh precision
  rw [pow_add, ← div_div, div_eq_mul_one_div (1/(2:ℝ)^D)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ hl.le
  rw [Nat.mul_comm, pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hb 2)

theorem exp_bound (T : ℝ) : exp (2*T) ≤ 2^(2*⌈2*T⌉₊) := by
  have h := Nat.le_ceil (2*T)
  have h' : (8:ℝ)*(2*T/4) ≤ ((2*⌈2*T⌉₊ : ℕ):ℝ) := by push_cast; linarith
  simpa only [show (4:ℝ)*(2*T/4) = 2*T by ring] using EscapeSeries.major h'

theorem cap (hw : 0 < W) (ht : G W = T) (P : ℕ) :
    W ≤ (2:ℝ)^(P+head T) * mesh P := by
  obtain ⟨a,_⟩ := EscapeHorizon.large hw.le ht
  have hb : W ≤ (2:ℝ)^(head T) := by
    unfold head
    rw [pow_add]
    linarith [exp_bound T]
  unfold mesh
  rw [pow_add, mul_comm ((2:ℝ)^P), mul_assoc, mul_one_div, div_self (by positivity), mul_one]
  exact hb

theorem relative (b : ℕ) : 256*mesh (b+16) ≤ mesh b := by
  unfold mesh
  rw [pow_add]
  field_simp
  norm_num

#print axioms precision_ge
#print axioms radius
#print axioms exp_bound
#print axioms cap
#print axioms relative
end
end Periodic.EscapeScaleGrid
