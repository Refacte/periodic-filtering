import GridLog
import Mathlib.Data.Nat.Sqrt
namespace Periodic.GridRoot
noncomputable section
open Real
set_option maxHeartbeats 1200000
variable {H V Y : ℕ} {a b : ℝ}

def step (H V Y : ℕ) : ℕ := ((2*Y-H-V)*H-1).sqrt+1

theorem squares (hH : 0 < H) (hY : H+V ≤ Y) :
    (step H V Y-1)^2 < (2*Y-H-V)*H ∧ (2*Y-H-V)*H ≤ (step H V Y)^2 := by
  let n := (2*Y-H-V)*H
  have hn : 0 < n := Nat.mul_pos (by omega) hH
  have ha := Nat.sqrt_le (n-1)
  rw [← sq] at ha
  have hb : n-1 < ((n-1).sqrt+1)^2 := Nat.lt_succ_sqrt' _
  change ((n-1).sqrt+1-1)^2 < n ∧ n ≤ ((n-1).sqrt+1)^2
  rw [Nat.add_sub_cancel]
  omega

theorem rounding (hH : 0 < H) (hY : H+V ≤ Y) :
    let x := √(2*((Y:ℝ)/H)-1-(V:ℝ)/H)
    x ≤ (step H V Y:ℝ)/H ∧ (step H V Y:ℝ)/H ≤ x + 1/H := by
  obtain ⟨u,w⟩ := squares hH hY
  have h1 : 1 ≤ step H V Y := Nat.succ_pos _
  have h2 : H ≤ 2*Y := by omega
  have h3 : V ≤ 2*Y-H := by omega
  have ha : (((step H V Y-1:ℕ):ℝ))^2 ≤ ((2*Y-H-V:ℕ):ℝ)*H := by exact_mod_cast u.le
  have hb : ((2*Y-H-V:ℕ):ℝ)*H ≤ (step H V Y:ℝ)^2 := by exact_mod_cast w
  rw [Nat.cast_sub h1, Nat.cast_sub h3, Nat.cast_sub h2] at ha
  rw [Nat.cast_sub h3, Nat.cast_sub h2] at hb
  push_cast at ha hb
  constructor
  · apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    field_simp
    linarith
  · rw [← sub_le_iff_le_add]
    apply le_sqrt_of_sq_le
    field_simp
    linarith

theorem propagate (hH : 0 < H) (ha : 1+(V:ℝ)/H ≤ a)
    (hb : 1 ≤ b) (h : b^2 = 2*a-1-(V:ℝ)/H) (hy : a ≤ (Y:ℝ)/H) :
    b ≤ (step H V Y:ℝ)/H ∧
    log ((step H V Y:ℝ)/H)-log b ≤ log ((Y:ℝ)/H)-log a + 1/H := by
  have hu := ha.trans hy
  have hv : (0:ℝ) ≤ (V:ℝ)/H := by positivity
  have hy' : H+V ≤ Y := by
    field_simp at hu
    exact_mod_cast hu
  obtain ⟨u,w⟩ := rounding hH hy'
  exact GridLog.step ha hy (by linarith) h (sq_sqrt (by linarith : 0 ≤ 2*((Y:ℝ)/H)-1-(V:ℝ)/H))
    hb (sqrt_nonneg _) u w (by positivity)

#print axioms squares
#print axioms rounding
#print axioms propagate
end
end Periodic.GridRoot
