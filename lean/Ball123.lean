import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
namespace Filter123.Ball

theorem point (m : ℕ) (c w x : ℕ → ℝ) (b : ℝ)
    (hw : 0 < w m) (hs : Summable fun i => (w i*x i)^2)
    (hr : (∑' i, (w i*x i)^2) < b^2) (hm : b ≤ w m*c m) (hb : 0 < b) :
    0 < c m+x m := by
  have h := lt_of_le_of_lt (hs.le_tsum m (fun i _ => sq_nonneg _)) hr
  by_contra! hx
  have h1 : w m*x m ≤ -b := by
    linarith [mul_le_mul_of_nonneg_left hx hw.le]
  nlinarith

theorem spike (w : ℕ → ℝ) (m : ℕ) (a : ℝ) :
    ∃ x : ℕ → ℝ, x m = -a ∧ (∀ i, i ≠ m → x i = 0) ∧
      Summable (fun i => (w i*x i)^2) ∧
      (∑' i, (w i*x i)^2) = (w m*a)^2 := by
  let x := fun i : ℕ => if i=m then -a else (0:ℝ)
  have h : ∀ i, i ≠ m → (w i*x i)^2 = 0 := by
    intro i hi
    simp [x,hi]
  refine ⟨x, by simp [x], fun i hi => by simp [x,hi], ?_, ?_⟩
  · exact (hasSum_single m h).summable
  · rw [tsum_eq_single m h]
    simp [x]

theorem radius (w c : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (hw : ∀ i, 0 < w i) (hc : ∀ i, 0 < c i) :
    (∀ x : ℕ → ℝ, Summable (fun i => (w i*x i)^2) →
      (∑' i, (w i*x i)^2) < b^2 → ∀ i, 0 < c i+x i) ↔
    ∀ m, b ≤ w m*c m := by
  constructor
  · intro h m
    by_contra! he
    obtain ⟨x, hx, _, hs, ht⟩ := spike w m (c m)
    have hlt := pow_lt_pow_left₀ he (mul_pos (hw m) (hc m)).le (by decide : 2 ≠ 0)
    have hh := h x hs (ht.trans_lt hlt) m
    linarith
  · intro h x hs ht m
    exact point m c w x b (hw m) hs ht (h m) hb

#print axioms point
#print axioms spike
#print axioms radius
end Filter123.Ball
