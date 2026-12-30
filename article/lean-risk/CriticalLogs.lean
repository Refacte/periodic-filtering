import CriticalBits
import CriticalLogFloor
namespace Periodic.CriticalLogs
open CriticalAtanh CriticalNormalize CriticalBits CriticalLogFloor
noncomputable section
set_option maxHeartbeats 1000000
variable {A B : ℕ}

def shift (A B : ℕ) : ℤ := (normalizer A B).2

def top (A B : ℕ) : ℤ := (A:ℤ)*2^(shift A B).toNat

def bottom (A B : ℕ) : ℤ := (B:ℤ)*2^(-shift A B).toNat

def logs (A B P : ℕ) : ℤ :=
  logFloor (top A B) (bottom A B) P - shift A B * logFloor 2 1 P

theorem signed_scale (z : ℤ) :
    (2:ℝ)^z.toNat / (2:ℝ)^(-z).toNat = (2:ℝ)^z := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]
  congr 1
  omega

theorem shift_eq (hA : 0 < A) (hB : 0 < B) :
    shift A B = -exponent ((A:ℝ)/B) := by
  rw [shift, normalize hA hB]

theorem quotient (hA : 0 < A) (hB : 0 < B) :
    (top A B:ℝ)/(bottom A B:ℝ) = normalized ((A:ℝ)/B) := by
  unfold top bottom normalized
  push_cast
  rw [mul_div_mul_comm, signed_scale, shift_eq hA hB, zpow_neg, div_eq_mul_inv _ ((2:ℝ)^_ : ℝ)]

theorem value (hA : 0 < A) (hB : 0 < B) (P : ℕ) :
    (logs A B P:ℝ)/2^P = logValue ((A:ℝ)/B) P := by
  unfold logs logValue approx
  rw [CriticalLogFloor.exact (by unfold top; positivity : 0 < top A B)
    (by unfold bottom; positivity : 0 < bottom A B), quotient hA hB,
    CriticalLogFloor.exact (by decide : (0:ℤ) < 2) (by decide : (0:ℤ) < 1),
    shift_eq hA hB]
  push_cast
  rw [div_one]
  ring

theorem signed {u v : ℤ} (hu : u < 0) (hv : 0 < v) (P : ℕ) :
    (logs (-u).toNat v.toNat P:ℝ)/2^P = logValue (-(u:ℝ)/v) P := by
  rw [value (by omega : 0 < (-u).toNat) (by omega : 0 < v.toNat)]
  congr 2
  · exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -u)
  · exact_mod_cast Int.toNat_of_nonneg hv.le

#print axioms signed_scale
#print axioms shift_eq
#print axioms quotient
#print axioms value
#print axioms signed
end
end Periodic.CriticalLogs

