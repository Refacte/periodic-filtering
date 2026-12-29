import Init

namespace Filter133.Terminal
set_option maxRecDepth 16000
set_option maxHeartbeats 0

-- Exact integers. The radius argument d is in millionths, n = (L+1)/2.
def fac : Nat → Nat
| 0 => 1
| i+1 => (i+1)*fac i
def wNum (k : Nat) := (197392089 * 4096)^k
def wDen (k : Nat) := 10000000^k * fac (k-1) * 4503063779
def etaNum (k _d n : Nat) :=
  21000^(k+5) * 4200 * 1155000^(2*n)
def etaDen (k d n : Nat) :=
  2450^(k+5) * (d*d*21000)^n
def cost (k d n a b : Nat) : Prop :=
  b * wNum k * etaNum k d n * 18 * 88008 * 100 <
    a * wDen k * etaDen k d n * 81
def tailTest (k d n a b : Nat) : Prop :=
  b * 9 * 21000 * 145 * wNum k * etaNum k d n * 2450^5 <
    a * wDen k * etaDen k d n * 21000^5

theorem short_terminal : cost 322 32480 1001 (405 * 226 * 227) (100000 * 321 * 320) := by
  unfold cost
  decide +kernel
theorem deep_terminal : cost 543 15536 3376 (12 * 1000) (10^30 * 1001) := by
  unfold cost
  decide +kernel
theorem short_tail : tailTest 322 32480 1001 613 (10^9) := by
  unfold tailTest
  decide +kernel
theorem deep_tail : tailTest 543 15536 3376 4 (10^33) := by
  unfold tailTest
  decide +kernel
theorem short_tube : 10^705 * etaNum 543 32480 1001 < etaDen 543 32480 1001 := by
  decide +kernel
theorem deep_tube : 10^705 * etaNum 543 15536 3376 < etaDen 543 15536 3376 := by
  decide +kernel
theorem gaps : 360*2450 < 424*(2450-360) ∧ 2400*21000 < 2799*(21000-2400) ∧
    2*100*100 < 6*360*26 ∧ 2*26*100*5 < 360*75 ∧ 2*100*1000*5 < 2400*486 := by
  decide +kernel

#print axioms short_terminal
#print axioms deep_terminal
#print axioms short_tail
#print axioms deep_tail
#print axioms short_tube
#print axioms deep_tube
#print axioms gaps
end Filter133.Terminal
