import CriticalChains
import EscapeCut
import Mathlib.Data.Nat.Sqrt
namespace Periodic.CriticalReverse
noncomputable section
open Real Periodic.CriticalChains
set_option maxHeartbeats 1000000
variable {H Y : ℕ} {u w e : ℝ}

def root (w : ℝ) := √(2*w-1)

/-- Positive branch of the reverse integer loop. -/
def step (H Y : ℕ) : ℕ := ((2*Y-H)*H-1).sqrt+1

def steps (H Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | j+1 => step H (steps H Y j)

theorem unit (hw : 1 ≤ w) : 1 ≤ root w := by
  unfold root
  exact le_sqrt_of_sq_le (by linarith)

theorem squares (hH : 0 < H) (hY : H ≤ Y) :
    (step H Y-1)^2 < (2*Y-H)*H ∧ (2*Y-H)*H ≤ (step H Y)^2 := by
  let n := (2*Y-H)*H
  have hn : 0 < n := Nat.mul_pos (by omega) hH
  have ha := Nat.sqrt_le (n-1)
  rw [← sq] at ha
  have hb : n-1 < ((n-1).sqrt+1)^2 := Nat.lt_succ_sqrt' _
  change ((n-1).sqrt+1-1)^2 < n ∧ n ≤ ((n-1).sqrt+1)^2
  rw [Nat.add_sub_cancel]
  omega

theorem rounding (hH : 0 < H) (hY : H ≤ Y) :
    root ((Y:ℝ)/H) ≤ (step H Y:ℝ)/H ∧
    (step H Y:ℝ)/H ≤ root ((Y:ℝ)/H) + 1/H := by
  obtain ⟨a,b⟩ := squares hH hY
  have h1 : 1 ≤ step H Y := Nat.succ_pos _
  have h2 : H ≤ 2*Y := by omega
  have ha : (((step H Y-1:ℕ):ℝ))^2 ≤ ((2*Y-H:ℕ):ℝ)*H := by exact_mod_cast a.le
  have hb : ((2*Y-H:ℕ):ℝ)*H ≤ (step H Y:ℝ)^2 := by exact_mod_cast b
  rw [Nat.cast_sub h1, Nat.cast_sub h2] at ha
  rw [Nat.cast_sub h2] at hb
  push_cast at ha hb
  unfold root
  constructor
  · apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    field_simp
    linarith
  · rw [← sub_le_iff_le_add]
    apply le_sqrt_of_sq_le
    field_simp
    linarith

theorem contraction (hw : 1 ≤ w) (he : 0 ≤ e) (hu : u ≤ exp e * w) :
    root u ≤ exp e * root w := by
  have hp := one_le_exp he
  have ha := mul_nonneg (sub_nonneg.mpr hw)
    (mul_nonneg (exp_pos e).le (sub_nonneg.mpr hp))
  unfold root
  apply sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow, sq_sqrt (by linarith)]
  nlinarith only [hu,ha,sq_nonneg (exp e-1)]

theorem propagate (hw : 1 ≤ w) (he : 0 ≤ e) (hH : 0 < H)
    (lo : w ≤ (Y:ℝ)/H) (hi : (Y:ℝ)/H ≤ exp e * w) :
    root w ≤ (step H Y:ℝ)/H ∧ (step H Y:ℝ)/H ≤ exp (e+1/H)*root w := by
  have hY : H ≤ Y := by
    exact_mod_cast (one_le_div (by positivity : (0:ℝ) < H)).mp (hw.trans lo)
  obtain ⟨a,b⟩ := rounding hH hY
  have hl : root w ≤ root ((Y:ℝ)/H) := sqrt_le_sqrt (by linarith)
  have h1 : 1 ≤ exp e * root w := one_le_mul_of_one_le_of_one_le (one_le_exp he) (unit hw)
  refine ⟨hl.trans a,?_⟩
  rw [exp_add]
  have ht := mul_le_mul_of_nonneg_right (add_one_le_exp (1/(H:ℝ)))
    (by linarith : 0 ≤ exp e * root w)
  linarith only [b,contraction hw he hi,ht,
    mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 1/H)]

theorem chain (hw : 1 ≤ w) (he : 0 ≤ e) (hH : 0 < H)
    (lo : w ≤ (Y:ℝ)/H) (hi : (Y:ℝ)/H ≤ exp e * w) (j : ℕ) :
    1 ≤ root^[j] w ∧ root^[j] w ≤ (steps H Y j:ℝ)/H ∧
    (steps H Y j:ℝ)/H ≤ exp (e+j*(1/H))*root^[j] w := by
  induction j with
  | zero => simpa [steps] using And.intro hw (And.intro lo hi)
  | succ n ih =>
    rw [steps, Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact ⟨unit ih.1, propagate ih.1 (by positivity) hH ih.2.1 ih.2.2⟩

#print axioms unit
#print axioms squares
#print axioms rounding
#print axioms contraction
#print axioms propagate
#print axioms chain
end
end Periodic.CriticalReverse
