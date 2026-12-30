import RateBase
import RateLog
namespace Periodic.RateMargin
noncomputable section
open RateBase RateLog Real
set_option maxHeartbeats 2400000

variable {M x : ℝ}

theorem positive (hx : 4096 ≤ x) : 0 ≤ bits x :=
  Real.logb_nonneg (by norm_num) (by linarith)

theorem direct (hx : 4096 ≤ x) : 10*bits x+64 < x/8 := by
  have hl := lower hx
  have hu := margin hx (show 0 < x by linarith) (by linarith)
  have hs := sq_sqrt (show 0 ≤ x by linarith)
  nlinarith only [hs,hl,hu,sq_nonneg (√x-16)]

theorem two (h : 4096 ≤ M) (k : ℕ) :
    10*bits (level M k)+64 < level M k - 4*shift M k ∧
    10*bits (level M k)+64 < shift M k - 4*after M k := by
  cases k with
  | zero =>
    rw [level,shift,after]
    constructor <;> linarith only [direct h,h]
  | succ k =>
    have hp : 0 < level M (k+1) := by linarith only [RateBase.floor h (k+1)]
    have e := margin (RateBase.floor h k) hp (ratios h k).2
    have eq : level M (k+1) = 16*level M k+32*√(level M k) := rfl
    rw [shift,after]
    constructor <;> linarith only [e,eq,sqrt_nonneg (level M k)]

theorem valid (h : 4096 ≤ M) (k : ℕ) :
    4*shift M k ≤ level M k ∧ 4*after M k ≤ shift M k := by
  obtain ⟨a,b⟩ := two h k
  have c := positive (RateBase.floor h k)
  constructor <;> linarith

theorem endpoints (h : 4096 ≤ M) (k : ℕ) :
    8*bits (level M k)+49 < level M k := by
  linarith only [direct (RateBase.floor h k),positive (RateBase.floor h k),RateBase.floor h k]

theorem between (h : 4096 ≤ M) (k : ℕ) :
    -shift M (k+1)+2*bits (level M (k+1))+15 ≤ -4*level M k+8*bits (level M k)+48 := by
  have p : 0 < level M k := by linarith only [RateBase.floor h k]
  have q : 0 < level M (k+1) := by linarith only [RateBase.floor h (k+1)]
  have w := seventeen p q (ratios h k).2
  rw [shift]
  linarith only [w,positive (RateBase.floor h k),sqrt_nonneg (level M k)]

#print axioms positive
#print axioms direct
#print axioms two
#print axioms valid
#print axioms endpoints
#print axioms between
end
end Periodic.RateMargin
