import Init

namespace Filter134.Compact
set_option maxRecDepth 16000
set_option maxHeartbeats 0

-- Degree n=(L+1)/2, d in millionths. 197392089 / 10^7 bounds 2 pi^2.
def fac : Nat → Nat
| 0 => 1
| i+1 => (i+1)*fac i
def gNum (k n dlt : Nat) :=
  (197392089*4096)^k * 21000^(k+dlt) * 4200 * 1155000^(2*n) *
    18 * 88008 * 100 * 1001
def gDen (k n dlt d : Nat) :=
  10000000^k * fac (k-1) * 4503063779 * 2450^(k+dlt) *
    (d*d*21000)^n * 81 * 1000
def budget (k n dlt d a b x y : Nat) : Prop :=
  b * gNum k n dlt < a * gDen k n dlt d ∧
  y * (k-1)*(k-2) * gNum k n dlt < x * 226*227 * gDen k n dlt d
-- R and D in millionths, C in thousandths.
def switchCap (R D C p : Nat) : Prop :=
  977000 < 4096*D ∧
  9*2000000000*4*88008*C*(4096*D)*15554^2002*10^p <
    1000*(4096*D-977000)*R^2002

theorem intermediate : budget 361 1176 5 30010 37 (10^8) 932 (10^9) := by
  unfold budget
  decide +kernel
theorem full_signed : budget 543 2201 5 22200 758 (10^33) 433 (10^32) := by
  unfold budget
  decide +kernel
theorem full_unsigned : budget 543 2201 28 22200 219 (10^11) 125 (10^10) := by
  unfold budget
  decide +kernel
theorem intermediate_switch : switchCap 30040 2640 210 556 := by
  unfold switchCap
  decide +kernel
theorem full_switch : switchCap 22230 1410 152 295 := by
  unfold switchCap
  decide +kernel
theorem walls :
    500*21000 < (1175-543-33)*(21000-500) ∧
    1500*21000 < (2200-543-33)*(21000-1500) ∧
    52*100*5 < 500*73 ∧ 52*100*5 < 1500*64 := by
  decide +kernel
theorem terminal_weights :
    1000*21000^548 < 2057*10^511*2450^548 ∧
    1000*21000^366 < 3144*10^341*2450^366 ∧
    2*10^21*2450^23 < 21000^23 := by
  decide +kernel

#print axioms intermediate
#print axioms full_signed
#print axioms full_unsigned
#print axioms intermediate_switch
#print axioms full_switch
#print axioms walls
#print axioms terminal_weights
end Filter134.Compact
