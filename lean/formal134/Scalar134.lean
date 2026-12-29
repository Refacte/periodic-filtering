import Compact134

open Filter134.Compact
namespace Filter134.Scalar
set_option maxRecDepth 60000
set_option maxHeartbeats 0

-- g / 1000 is a disk factor. rho = 59 / 10^7.
-- The upper score multiplier is (197392089 * 4096 / 10^7)^k / ((k-1)! * b).
-- Cap numerator c and denominator 10^d. Test < 10^(-p).
def test (k n g c d p : Nat) : Prop :=
  4096*59*1000 < g*10000000 ∧
  (197392089*4096*1000)^k * c * (4096*59*1000)^n * 10^p <
  (10000000*g)^k * fac (k-1) * 4503063779 * 10^d *
    ((g*10000000)^n - (4096*59*1000)^n)
def measured (k places scale p : Nat) : Prop :=
  197392089^k * scale * 10^p < 59^k * fac (k-1) * 4503063779 * 10^places

theorem full_terminal : budget 543 2001 5 24620 102 (10^34) 59 (10^33) := by
  unfold budget
  decide +kernel

theorem full_switch : switchCap 24640 1548 199 350 := by
  unfold switchCap
  decide +kernel

theorem late_terminal : budget 369 1176 5 30760 3857 (10^9) 14 (10^6) := by
  unfold budget
  decide +kernel

theorem full_alias :
    test 543 744 1670 14 46 127 ∧ test 543 744 1220 2 148 54 ∧
    test 543 744 977 2 240 22 ∧ test 543 744 310 1 874 15 := by
  unfold test
  decide +kernel

theorem full_measurement : measured 543 2320 24000000000 24 := by
  unfold measured
  decide +kernel

theorem late_alias :
    test 369 489 1670 14 46 11 ∧ test 369 489 1220 32796 155 0 ∧
    test 369 489 977 5600000 240 0 := by
  unfold test
  decide +kernel

theorem late_measurement : measured 369 1619 16404300 0 := by
  unfold measured
  decide +kernel

-- All three error components in units 1/10^9. Held allowance 1/10^9.
theorem late_rounding :
    10^11*32796*2800000*30850 >
      (10^11*(32796+2800000) + 32796*2800000) * 10^9 ∧
    6096000 * 16404300 > 100000 * 10^9 ∧
    6096000+30850+1 < 6127000 ∧ 6127000+3857 < 6140000 := by
  decide +kernel

theorem tails :
    1300*21000 < (2000-543-33)*(21000-1300) ∧ 52*1000*5 < 1300*675 ∧
    52*100*5 < 500*74 := by
  decide +kernel

#print axioms full_terminal
#print axioms full_switch
#print axioms late_terminal
#print axioms full_alias
#print axioms full_measurement
#print axioms late_alias
#print axioms late_measurement
#print axioms late_rounding
#print axioms tails
end Filter134.Scalar
