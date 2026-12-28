import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace Filter119.Readout

-- Uniform result, valid for arbitrary sets of indices and orientations.
theorem signed {I : Type*} (b x : I → ℝ) (pos : I → Prop)
    (he : ∀ i, |x i - b i| ≤ 1/10^11)
    (hp : ∀ i, pos i → 1/10^5 < b i)
    (hn : ∀ i, ¬ pos i → b i < -(1/10^5)) :
    (∀ i, pos i → 9/10^6 < x i) ∧
    (∀ i, ¬ pos i → x i < -(9/10^6)) := by
  constructor
  · intro i hi
    linarith [(abs_le.mp (he i)).1, hp i hi]
  · intro i hi
    linarith [(abs_le.mp (he i)).2, hn i hi]

-- Absolute charges measured in units of 10^(-48) for the state,
-- and units of 10^(-43) for the stripped coefficient.
theorem debit (u v w e : ℝ) (hu : u ≤ 2 / 10^15) (hv : v ≤ 13/10)
    (hw : w ≤ 2/1000)
    (he : 10^5*e ≤ 77000000*u + 88000*v + (501/1000)*8*w) :
    e < 23/20 := by
  linarith

-- x and y are the two normalized outputs in units 10^559 and 10^562.
theorem both (e x y : ℝ) (hd : e < 23/20)
    (hx : |x| ≤ 72/10 * e + 1/100)
    (hy : |y| ≤ 128/100 * e + 1/1000) :
    |x| < 83/10 ∧ |y| < 15/10 := by
  constructor <;> linarith
#print axioms signed
#print axioms debit
#print axioms both
end Filter119.Readout
