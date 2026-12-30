import PoleGram
namespace Periodic.PoleSchedule
noncomputable section
set_option maxHeartbeats 2000000

/-- Count blocks from the last, with index zero at the slowest spike. -/
def rate : ℕ → ℕ
  | 0 => 62
  | i+1 => 16*rate i+30

def offset : ℕ → ℕ
  | 0 => 14
  | i+1 => 7*rate i+6+offset i

def gap : ℕ → ℕ
  | 0 => 14
  | i+1 => 4*rate i+6

/-- Distance d is measured back from knot 2k. -/
def power (i d : ℕ) : ℤ :=
  offset i + (rate i : ℤ) * ((d : ℤ)-2-4*i)

theorem bounds (i : ℕ) :
    62 ≤ rate i ∧ 14 ≤ offset i ∧ 2*offset i ≤ rate i ∧ rate i ≤ 5*offset i := by
  induction i with
  | zero => norm_num [rate,offset]
  | succ i ih =>
    rw [rate,offset]
    omega

theorem rising : StrictMono rate := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [rate]
  omega

theorem scales (i : ℕ) :
    rate i = 4*gap i+6 ∧ gap i+2 = 4^(2*i+2) ∧ rate i+2 = 4^(2*i+3) := by
  induction i with
  | zero => norm_num [rate,gap]
  | succ i h =>
    have s : gap (i+1)+2 = 4^(2*(i+1)+2) := by
      rw [show 2*(i+1)+2=2*i+3+1 by omega,pow_succ,← h.2.2,gap]
      ring
    refine ⟨by rw [gap,rate]; omega,s,?_⟩
    rw [show 2*(i+1)+3=2*(i+1)+2+1 by omega,pow_succ,← s,rate,gap]
    ring

theorem center (i a : ℕ) :
    power i (4*i+2+a) = (offset i : ℤ) + (rate i : ℤ)*a := by
  unfold power
  push_cast
  ring

theorem earlier {i d : ℕ} (h : d < 4*i+2) :
    2*power i d ≤ -(rate i : ℤ) := by
  have s : (d:ℤ)-2-4*i ≤ -1 := by omega
  have k := mul_le_mul_of_nonneg_left s (show (0:ℤ) ≤ rate i by omega)
  have b := bounds i
  unfold power
  omega

theorem separation {i d : ℕ} (h : 4*(i+1)+2 ≤ d) :
    power i d+14 ≤ power (i+1) d := by
  have hd : (0:ℤ) ≤ (d:ℤ)-2-4*(i+1) := by omega
  have hh := mul_nonneg (show (0:ℤ) ≤ 15*rate i+30 by omega) hd
  have hl : (62:ℤ) ≤ rate i := by exact_mod_cast (bounds i).1
  unfold power
  rw [offset,rate]
  push_cast
  linarith only [hh,hl]

theorem after {i j d : ℕ} (hij : i ≤ j) (h : 4*j+2 ≤ d) :
    power i d+14*((j:ℤ)-i) ≤ power j d := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    simp [hi]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    have a := ih (by omega) (by omega)
    have t := separation h
    omega

#print axioms bounds
#print axioms rising
#print axioms scales
#print axioms center
#print axioms earlier
#print axioms separation
#print axioms after
end
end Periodic.PoleSchedule
