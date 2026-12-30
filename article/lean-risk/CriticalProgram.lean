import CriticalLogs
import CriticalProfile
import CriticalInteger
namespace Periodic.CriticalProgram
open CriticalHorner CriticalInteger CriticalDenom CriticalProfile CriticalPrecision
open CriticalChains CriticalRoot CriticalLog
noncomputable section
set_option maxHeartbeats 1600000
variable {u v : ℤ} {P M m d : ℕ} {t : ℝ}

/-- The rational expression in the last stage of the phase computation.
    The logarithm and both Horner evaluations use integer loops. -/
def amount (m M P : ℕ) (u v : ℤ) : ℚ :=
  (2*2^P:ℚ)/v - (2*2^P:ℚ)/u + (CriticalLogs.logs (-u).toNat v.toNat P:ℚ)/2^P +
    ((scan (values m) v P m (m+1) - scan (values m) u P m (m+1) : ℤ) : ℚ) /
      ((q m:ℚ)*2^(m*P)) - 2*M - 2

def dyadic (d : ℕ) (z : ℚ) : ℚ := (⌊z*(2^d*16)⌋ : ℚ)/(2^d*16)

def center (t : ℝ) (d : ℕ) : ℚ :=
  let m := order d
  let M := 32*m
  let P := precision d M
  dyadic d (amount m M P (CriticalNegative.units P M) (CriticalPositive.units t P M))

theorem amount_eq (hu : u < 0) (hv : 0 < v) (m M P : ℕ) :
    (amount m M P u v:ℝ) = estimate m M P ((u:ℝ)/2^P) ((v:ℝ)/2^P) := by
  have hp := CriticalInteger.paired m P u v
  unfold amount estimate
  push_cast at hp ⊢
  rw [hp, CriticalLogs.signed hu hv]
  have hs : -((u:ℝ)/2^P) / ((v:ℝ)/2^P) = -(u:ℝ)/v := by field_simp
  rw [hs, div_div_eq_mul_div, div_div_eq_mul_div]

theorem floor_cast (z : ℚ) : ⌊(z:ℝ)⌋ = ⌊z⌋ := by
  apply Int.floor_eq_iff.mpr
  exact_mod_cast Int.floor_eq_iff.mp (rfl : ⌊z⌋ = ⌊z⌋)

theorem dyadic_eq (d : ℕ) (z : ℚ) : (dyadic d z:ℝ) = roundDown d z := by
  have h := floor_cast (z*(2^d*16))
  push_cast at h
  unfold dyadic roundDown
  push_cast
  rw [h]

theorem signs (ht : 1 ≤ t) (ht' : t ≤ 2) (hM : M = 32*((d+9)/2))
    (hP : P = d+6*M.size+24) :
    CriticalNegative.units P M < 0 ∧ 0 < CriticalPositive.units t P M := by
  have hr : 0 < r t := by linarith [(spec ht ht').1]
  have hn := (CriticalNegative.forward P M).2.1.trans_lt (left M).2
  have hp := (reverse_step hr M).1.trans_le (rounded ht ht' hM hP).1
  unfold CriticalNegative.value at hn
  rw [div_lt_iff₀ (by positivity), zero_mul] at hn
  rw [div_pos_iff_of_pos_right (by positivity)] at hp
  exact_mod_cast And.intro hn hp

theorem center_eq (ht : 1 ≤ t) (ht' : t ≤ 2) (d : ℕ) :
    (center t d:ℝ) = profile t d := by
  have h := signs ht ht' (d := d) (M := 32*order d)
    (P := precision d (32*order d)) rfl rfl
  dsimp only [center, profile]
  rw [dyadic_eq, amount_eq h.1 h.2]
  rfl

theorem enclosure (ht : 1 ≤ t) (ht' : t ≤ 2) (hd : 4 ≤ d) :
    ((center t d - 1/2^d : ℚ):ℝ) ≤ phase (r t) ∧
    phase (r t) ≤ ((center t d + 1/2^d : ℚ):ℝ) := by
  push_cast
  rw [center_eq ht ht']
  exact CriticalProfile.enclosure ht ht' hd

#print axioms amount_eq
#print axioms floor_cast
#print axioms dyadic_eq
#print axioms signs
#print axioms center_eq
#print axioms enclosure
end
end Periodic.CriticalProgram

