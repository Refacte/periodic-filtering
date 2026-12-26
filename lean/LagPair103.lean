import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Filter103.LagPair103
set_option maxHeartbeats 2000000

theorem endTerms (a d b : ℝ) (ha : 2*a ≤ d) (hd : d ≤ 2.9*b) :
    a ≤ 1.45*b := by linarith

theorem lagRoom (n m : ℕ) (hn : 17 ≤ n) (hm : m ≤ 14) :
    m-2 < n-4 ∧ m-2 < n-2 := by omega

theorem firstLarge (x y : ℕ → ℕ) (i j : ℕ)
    (hx : 2 ≤ x i) (hy : 2 ≤ y j)
    (px : ∀ k < i, x k < 2) (py : ∀ k < j, y k < 2)
    (he : ∀ k, x k + (if k = i then 1 else 0) =
      y k + (if k = j then 1 else 0)) :
    i = j ∧ x = y := by
  have hij : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · have e := he i
      simp [h.ne] at e
      have := py i h
      omega
    · exact h
    · have e := he j
      simp [h.ne] at e
      have := px j h
      omega
  subst j
  exact ⟨rfl, funext (fun k => Nat.add_right_cancel (he k))⟩

theorem payLag (d p a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hd : 1.45*d ≤ p) (hh : a ≤ 1.45*b) :
    d*a ≤ p*b := by
  rcases le_total 0 d with h|h
  · nlinarith [mul_le_mul_of_nonneg_left hh h, mul_le_mul_of_nonneg_right hd hb]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg h ha) (mul_nonneg hp hb)

theorem twoPairs (d e p q a b u v r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : 1.45*d ≤ p) (he : 1.45*e ≤ q)
    (hh : a ≤ 1.45*b) (hk : u ≤ 1.45*v) (hr : r ≤ 0) :
    d*a-p*b+e*u-q*v+r ≤ 0 := by
  linarith [payLag d p a b ha hb hp hd hh, payLag e q u v hu hv hq he hk]

theorem kernel (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ 1) (hv : y ≤ 1) :
    0.19 ≤ 1+x*y-0.81*(x+y) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv), mul_nonneg hx hy]

theorem linearMargin (a : ℝ) (ha : a ≤ 0.34) :
    0.52 ≤ 2-3*0.19-8*a/3 ∧ 2*7.1*a/3 ≤ 1.62 := by constructor <;> linarith

theorem tailMargin : (2.1:ℝ)^2/(6*(1-2.1^2/20)) < 0.19*5.1 := by norm_num

#print axioms endTerms
#print axioms lagRoom
#print axioms firstLarge
#print axioms payLag
#print axioms twoPairs
#print axioms kernel
#print axioms linearMargin
#print axioms tailMargin

end Filter103.LagPair103
end
