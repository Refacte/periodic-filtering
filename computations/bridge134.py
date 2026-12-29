"""Connect the kernel's 100 separate Gaussian integer tests with a real-valued implication."""
from pathlib import Path as P
import sys,re
assert __debug__
def proof(m,top=369):
    assert m>102
    s="""import Dots134
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Filter134.Score
open Filter134.Dots
set_option maxHeartbeats 0
set_option maxRecDepth 60000

def numerator (k : Nat) : Int := signedSum k * 197392088^k
def denominator (k : Nat) : Int := 489 * (2^11200) * 59^k * 4503063781 * (fac (k-1) : Int)

theorem all_checks (k : Nat) (lo : 270 ≤ k) (hi : k ≤ TOP) : passes k := by
  interval_cases k
""".replace('TOP',str(top))
    s+=''.join('  · exact slot%d\n'%k for k in range(270,top+1))
    s+="""
theorem positive (k : Nat) : 0 < fac k := by
  induction k with
  | zero => decide
  | succ k h => rw [fac]; exact Nat.mul_pos h (Nat.succ_pos _)

theorem lower (k : Nat) (lo : 270 ≤ k) (hi : k ≤ TOP) :
    (MINIMUM : ℤ) * denominator k ≤ 100 * numerator k := by
  have t := all_checks k lo hi
  unfold passes at t
  unfold numerator denominator
  simpa only [mul_assoc] using t

theorem reserve (k : Nat) (lo : 270 ≤ k) (hi : k ≤ TOP) (g c : ℝ)
    (hc : c ≤ 1000001/1000000)
    (herr : (numerator k : ℝ) ≤ (g+11/1000) * (denominator k : ℝ)) :
    c < g ∧ MINIMUM/100 - (11:ℝ)/1000 ≤ g := by
  have H : (MINIMUM : ℝ) * (denominator k : ℝ) ≤ 100 * (numerator k : ℝ) := by
    exact_mod_cast lower k lo hi
  have h : 0 < denominator k := by
    unfold denominator
    have hp := positive (k-1)
    positivity
  have hd : (0:ℝ) < denominator k := by exact_mod_cast h
  have hG : (MINIMUM:ℝ)/100 - 11/1000 ≤ g := by
    apply le_of_mul_le_mul_right _ hd
    linarith only [H,herr]
  exact ⟨by linarith,hG⟩

#print axioms all_checks
#print axioms positive
#print axioms lower
#print axioms reserve
end Filter134.Score
""".replace('TOP',str(top)).replace('MINIMUM',str(m))
    return s
if __name__=='__main__':
    a=P('../lean/dots134/Dots134.lean').read_text(encoding='utf8')
    m=int(re.search(r'  \((\d+) : Int\) \* 489',a)[1])
    s=proof(m).encode('utf8')
    target=P('../lean/dots134/Score134.lean')
    if '--write' in sys.argv:target.write_bytes(s)
    assert target.read_bytes()==s
    print('PASS conditional score implication uses the same bound',m,'and all 100 slots')

