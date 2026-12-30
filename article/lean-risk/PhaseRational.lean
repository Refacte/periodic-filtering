import CriticalRational
namespace Periodic.PhaseRational
noncomputable section
open Periodic.CriticalBits Periodic.CriticalLogFloor Periodic.CriticalGridSize
open Periodic.CriticalPrecision Periodic.CriticalHorner Periodic.CriticalInteger
open Periodic.CriticalDenom
set_option maxHeartbeats 1200000

/-- A rational normalization test, avoiding even a comparison on real numbers. -/
def shift (A B : ℕ) : ℤ :=
  if 1 ≤ ((A:ℚ)/B) / (2:ℚ)^guess A B then -guess A B else -guess A B + 1

def logs (A B P : ℕ) : ℤ :=
  let k := shift A B
  logFloor ((A:ℤ)*2^k.toNat) ((B:ℤ)*2^(-k).toNat) P - k*logFloor 2 1 P

def amount (m M P : ℕ) (u v : ℤ) : ℚ :=
  (2*2^P:ℚ)/v - (2*2^P:ℚ)/u + (logs (-u).toNat v.toNat P:ℚ)/2^P +
    ((scan (values m) v P m (m+1) - scan (values m) u P m (m+1) : ℤ) : ℚ) /
      ((q m:ℚ)*2^(m*P)) - 2*M - 2

def center (t : ℚ) (d : ℕ) : ℚ :=
  let m := order d
  let M := 32*m
  let P := precision d M
  CriticalProgram.dyadic d (amount m M P
    (CriticalNegative.units P M) (CriticalRational.right t P M))

theorem shift_eq (A B : ℕ) : shift A B = CriticalLogs.shift A B := by
  have he : (1 ≤ ((A:ℚ)/B) / (2:ℚ)^guess A B) ↔ 1 ≤ shifted A B := by
    unfold shifted
    have hh := (Rat.cast_le (K := ℝ) (p := 1) (q := ((A:ℚ)/B) / (2:ℚ)^guess A B))
    push_cast at hh
    exact hh.symm
  unfold shift CriticalLogs.shift normalizer
  simp only [he]
  split <;> rfl

theorem logs_eq (A B P : ℕ) : logs A B P = CriticalLogs.logs A B P := by
  simp only [logs,shift_eq,CriticalLogs.logs,CriticalLogs.top,CriticalLogs.bottom]

theorem amount_eq (m M P : ℕ) (u v : ℤ) :
    amount m M P u v = CriticalProgram.amount m M P u v := by
  rw [amount,logs_eq]
  rfl

theorem center_eq (t : ℚ) (d : ℕ) : center t d = CriticalRational.center t d := by
  dsimp only [center,CriticalRational.center]
  rw [amount_eq]

theorem enclosure {t : ℚ} {d : ℕ} (ht : 1 ≤ t) (ht' : t ≤ 2) (hd : 4 ≤ d) :
    ((center t d - 1/2^d : ℚ):ℝ) ≤ CriticalLog.phase (CriticalRoot.r t) ∧
    CriticalLog.phase (CriticalRoot.r t) ≤ ((center t d + 1/2^d : ℚ):ℝ) := by
  rw [center_eq]
  exact CriticalRational.enclosure ht ht' hd

#print axioms shift_eq
#print axioms logs_eq
#print axioms amount_eq
#print axioms center_eq
#print axioms enclosure
end
end Periodic.PhaseRational
