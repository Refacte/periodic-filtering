import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Filter135.Affine
noncomputable section

def rate (a p r : ℝ) := a^2*(p/(1+r))^2

theorem change (a : ℝ) {p r : ℝ} (hp : 0 < p) (hr : 0 < r) :
    rate a (p*r) r * (1/(p*r)^2-1/p^2) = a^2*((1-r)/(1+r)) := by
  unfold rate
  field_simp
  ring

theorem decrease (a : ℝ) {p r s : ℝ} (hp : 0 < p) (hr : 0 < r) (hu : r < 1)
    (hs : 0 < s) (hv : s < 1) : rate a (p*s) s ≤ rate a p r := by
  have h : p*s/(1+s) ≤ p/(1+r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hw : s*(1+r) ≤ 1+s := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hw hp.le]
  unfold rate
  have ht : 0 ≤ p*s/(1+s) := by positivity
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
  nlinarith

def G (S T : ℕ → ℝ) (B : ℝ) (m i : ℕ) := (B+S m-S i)/(T m-T i)

variable {S T h : ℕ → ℝ} {B : ℝ} {m i j : ℕ}

theorem forward (inc : ∀ l, S (l+1)-S l = h (l+1)*(T (l+1)-T l))
    (ht : StrictMono T) (hm : i+1 < m) :
    (G S T B m (i+1) ≤ G S T B m i ↔ G S T B m (i+1) ≤ h (i+1)) := by
  have hu : 0 < T (i+1)-T i := sub_pos.mpr (ht (Nat.lt_succ_self i))
  have hv : 0 < T m-T (i+1) := sub_pos.mpr (ht hm)
  have hw : 0 < T m-T i := by linarith
  have h1 : G S T B m (i+1)*(T m-T (i+1)) = B+S m-S (i+1) := by
    unfold G
    rw [div_mul_cancel₀ _ hv.ne']
  conv_lhs => rhs; unfold G
  rw [le_div_iff₀ hw]
  conv_rhs => rw [← mul_le_mul_iff_left₀ hu]
  constructor <;> intro h0 <;> linarith only [h1, inc i, h0]

theorem backward (inc : ∀ l, S (l+1)-S l = h (l+1)*(T (l+1)-T l))
    (ht : StrictMono T) (hm : i+1 < m) (hi : G S T B m i < G S T B m (i+1)) :
    h (i+1) < G S T B m i := by
  have hu : 0 < T (i+1)-T i := sub_pos.mpr (ht (Nat.lt_succ_self i))
  have hv : 0 < T m-T (i+1) := sub_pos.mpr (ht hm)
  have hw : 0 < T m-T i := by linarith
  have h1 : G S T B m i*(T m-T i) = B+S m-S i := by
    unfold G
    rw [div_mul_cancel₀ _ hw.ne']
  conv_rhs at hi => unfold G
  rw [lt_div_iff₀ hv] at hi
  apply lt_of_mul_lt_mul_right _ hu.le
  linarith only [h1, inc i, hi]

theorem strict_tail (inc : ∀ l, S (l+1)-S l = h (l+1)*(T (l+1)-T l))
    (ht : StrictMono T) (hd : ∀ l, h (l+2) ≤ h (l+1)) (hm : i+2 < m)
    (hi : G S T B m i < G S T B m (i+1)) :
    G S T B m (i+1) < G S T B m (i+2) := by
  by_contra! ge
  have hs := (forward inc ht hm).mp ge
  have hw := backward inc ht (by omega) hi
  have val : G S T B m (i+1) ≤ h (i+2) := by
    have hu := sub_pos.mpr (ht hm)
    have hv := sub_pos.mpr (ht (show i+1 < m by omega))
    change G S T B m (i+2) ≤ h (i+2) at hs
    unfold G at hs ⊢
    rw [div_le_iff₀ hu] at hs
    rw [div_le_iff₀ hv]
    linarith only [hs, inc (i+1)]
  linarith [hd i]

theorem retained (inc : ∀ l, S (l+1)-S l = h (l+1)*(T (l+1)-T l))
    (ht : StrictMono T) (hd : ∀ u v, u ≤ v → h (v+1) ≤ h (u+1)) (hm : i+1 < m)
    (hi : G S T B m (i+1) ≤ G S T B m i) :
    G S T B (m+1) (i+1) ≤ G S T B (m+1) i := by
  have hw := (forward inc ht hm).mp hi
  apply (forward inc ht (Nat.lt_succ_of_lt hm)).mpr
  have hu : 0 < T m-T (i+1) := sub_pos.mpr (ht hm)
  have hv : 0 < T (m+1)-T m := sub_pos.mpr (ht (Nat.lt_succ_self m))
  have hl := mul_le_mul_of_nonneg_right (hd i m (by omega)) hv.le
  unfold G at *
  rw [div_le_iff₀ hu] at hw
  rw [div_le_iff₀ (show 0 < T (m+1)-T (i+1) by linarith)]
  linarith only [hl,inc m,hw]

theorem largest_minimum (inc : ∀ l, S (l+1)-S l = h (l+1)*(T (l+1)-T l))
    (ht : StrictMono T) (hd : ∀ l, h (l+2) ≤ h (l+1))
    (left : ∀ l < j, G S T B m (l+1) ≤ G S T B m l)
    (stop : j+1 < m → G S T B m j < G S T B m (j+1)) :
    (∀ l ≤ j, G S T B m j ≤ G S T B m l) ∧
    ∀ l, j < l → l < m → G S T B m j < G S T B m l := by
  constructor
  · have descend : ∀ k ≤ j, ∀ l ≤ k, G S T B m k ≤ G S T B m l := by
      intro k
      induction k with
      | zero =>
        intro _ l hl
        rw [show l = 0 by omega]
      | succ k ih =>
        intro hk l hl
        by_cases hkle : l = k+1
        · rw [hkle]
        · exact (left k hk).trans (ih (by omega) l (by omega))
    exact descend j le_rfl
  · have ascend : ∀ k, j ≤ k → k+1 < m →
        G S T B m j ≤ G S T B m k ∧ G S T B m k < G S T B m (k+1) := by
      intro k
      induction k with
      | zero =>
        intro hj hk
        have hz : j = 0 := by omega
        subst j
        exact ⟨le_rfl,stop hk⟩
      | succ k ih =>
        intro hj hk
        by_cases hjk : j = k+1
        · subst j
          exact ⟨le_rfl,stop hk⟩
        · have hv := ih (by omega) (by omega)
          exact ⟨hv.1.trans hv.2.le, strict_tail inc ht hd hk hv.2⟩
    intro l hj hl
    cases l with
    | zero => omega
    | succ k =>
      have hv := ascend k (by omega) hl
      exact hv.1.trans_lt hv.2

#print axioms change
#print axioms decrease
#print axioms forward
#print axioms backward
#print axioms strict_tail
#print axioms retained
#print axioms largest_minimum
end
end Filter135.Affine
