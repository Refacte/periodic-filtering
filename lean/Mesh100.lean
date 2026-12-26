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
namespace Filter100.Mesh100
set_option maxHeartbeats 1600000

theorem entropyBounds (u v e k : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v=1) (he : 0 ≤ e)
    (hk : -(Real.log 2) ≤ k) (hk' : k ≤ 0) :
    Real.exp (-e*Real.log 2) ≤ (u+v)*Real.exp (e*k) ∧
    (u+v)*Real.exp (e*k) ≤ 1 := by
  have : 0 ≤ u+v := add_nonneg hu hv
  rw [h, one_mul]
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos he hk')

theorem marginal (m c p z e : ℝ) (hm : 0 < m) (hc : 0 < c)
    (hp : p ≤ 3/(2*m*c)*z+e) : z+c*p ≤ (1+3/(2*m))*z+c*e := by
  have k := mul_le_mul_of_nonneg_left hp hc.le
  calc
    _ ≤ z+c*(3/(2*m*c)*z+e) := by linarith
    _ = _ := by field_simp; ring

theorem gronwallAux (u : ℕ → ℝ) (a b : ℝ) (hb : 0 ≤ b)
    (hu : ∀ n, u n ≤ a + b * ∑ i ∈ range n, u i) (n : ℕ) :
    a + b * ∑ i ∈ range n, u i ≤ a*(1+b)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    have e := mul_le_mul_of_nonneg_left (hu n) hb
    have k := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+b by linarith)
    nlinarith

theorem gronwall (u : ℕ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ n, u n ≤ a + b * ∑ i ∈ range n, u i) (n : ℕ) :
    u n ≤ a*Real.exp (n*b) := by
  refine (hu n).trans ((gronwallAux u a b hb hu n).trans ?_)
  rw [Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ ha
  apply pow_le_pow_left₀ (show 0 ≤ 1+b by linarith) _ n
  linarith [Real.add_one_le_exp b]

theorem twoOrders (s h y : ℝ) (hh : 0 < h) (e : ℝ) (he : e=s/h)
    (hy : y ≤ s^2/h) : y ≤ e*s := by
  rw [he]
  convert hy using 1
  field_simp

theorem escape (s : ℕ → ℝ) (good : ℕ → Prop)
    (blocks : ∀ S : ℝ, ∃ N, ∀ n ≥ N, s n ≤ S → good n)
    (bad : ∀ n, ¬good n) (M : ℝ) : ∃ N, ∀ n ≥ N, M < s n := by
  obtain ⟨N,h⟩ := blocks M
  exact ⟨N,fun n hn => lt_of_not_ge (fun hs => bad n (h n hn hs))⟩

#print axioms entropyBounds
#print axioms marginal
#print axioms gronwallAux
#print axioms gronwall
#print axioms twoOrders
#print axioms escape

end Filter100.Mesh100
end
