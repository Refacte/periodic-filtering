import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Filter128.AngularBound
variable {a : ℕ → ℝ}
def terms (a : ℕ → ℝ) (p : ℝ → ℝ) (i : ℕ) := (a i)^2*(p (1+a i))^2
def allowed (a : ℕ → ℝ) (tests : Set (ℝ → ℝ)) (z : ℝ) : Prop :=
  z ≤ 1 ∧ ∀ p ∈ tests, (1-z)^2*(p z)^2 ≤ ∑' i, terms a p i

theorem point (tests : Set (ℝ → ℝ)) (hs : ∀ p ∈ tests, Summable (terms a p)) (i : ℕ)
    (hi : 1+a i ≤ 1) : allowed a tests (1+a i) := by
  refine ⟨hi,fun p hp => ?_⟩
  have h := (hs p hp).le_tsum i (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [show 1-(1+a i) = -a i by ring, neg_sq]
  exact h

theorem nested (S T : Set (ℝ → ℝ)) (h : S ⊆ T) (z : ℝ)
    (hz : allowed a T z) : allowed a S z :=
  ⟨hz.1,fun p hp => hz.2 p (h hp)⟩

theorem conservative (tests : Set (ℝ → ℝ)) (hs : ∀ p ∈ tests, Summable (terms a p))
    (L : ℝ) (hl : L ≤ 1) (h : ∀ z, allowed a tests z → L ≤ z) :
    ∀ i, L ≤ 1+a i := by
  intro i
  rcases le_total (1+a i) 1 with hi|hi
  · exact h _ (point tests hs i hi)
  exact hl.trans hi

theorem exclude (tests : Set (ℝ → ℝ)) (p : ℝ → ℝ) (hp : p ∈ tests)
    (b : ℝ) (hb : b < 1) (hw : ∀ z ≤ b, 1 ≤ |p z|)
    (he : (∑' i, terms a p i) < (1-b)^2) :
    ∀ z, allowed a tests z → b < z := by
  intro z hz
  by_contra! h
  have hq := hw z h
  have hr : 1 ≤ (p z)^2 := by nlinarith [sq_abs (p z)]
  apply not_le.mpr he
  apply le_trans _ (hz.2 p hp)
  exact (show (1-b)^2 ≤ (1-z)^2 by nlinarith).trans
    (le_mul_of_one_le_right (sq_nonneg _) hr)

theorem multiplier (C q x e : ℝ) (_hl : 1 ≤ C) (hu : C ≤ 24) (he : 0 ≤ e)
    (hq : |q*C-1| ≤ e*C) :
    (1-24*e)*|x| ≤ |q*(C*x)| ∧ |q*(C*x)| ≤ (1+24*e)*|x| := by
  rw [← mul_assoc, abs_mul]
  have hh := mul_le_mul_of_nonneg_left hu he
  have hw : |q*C| ≤ 1+24*e := by
    rw [abs_le]
    constructor <;> nlinarith [(abs_le.mp hq).1,(abs_le.mp hq).2]
  have hd : 1-24*e ≤ |q*C| := by
    nlinarith [(abs_le.mp hq).1,le_abs_self (q*C)]
  exact ⟨mul_le_mul_of_nonneg_right hd (abs_nonneg _),mul_le_mul_of_nonneg_right hw (abs_nonneg _)⟩

theorem sign (C q x e : ℝ) (hl : 1 ≤ C) (hu : C ≤ 24) (he : 0 ≤ e)
    (hq : |q-1/C| ≤ e) (hb : |q*(C*x)| < 1-24*e) : 0 < 1+x := by
  have h0 : 0 < C := by linarith
  have hq' : |q*C-1| ≤ e*C := by
    have hr := mul_le_mul_of_nonneg_right hq (abs_nonneg C)
    rw [← abs_mul,sub_mul,one_div,inv_mul_cancel₀ h0.ne',abs_of_pos h0] at hr
    exact hr
  have hm := (multiplier C q x e hl hu he hq').1.trans_lt hb
  have hp : 0 < 1-24*e := (abs_nonneg _).trans_lt hb
  by_contra! h
  nlinarith [neg_le_abs x,mul_nonneg hp.le (show 0 ≤ |x|-1 by linarith [neg_le_abs x])]

#print axioms point
#print axioms nested
#print axioms conservative
#print axioms exclude
#print axioms multiplier
#print axioms sign
end Filter128.AngularBound
