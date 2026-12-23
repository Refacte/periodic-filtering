import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

noncomputable section
namespace Filter78.Cluster
set_option maxHeartbeats 600000

theorem straddle {u w v A B D : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hs : 0 < u+w) (ha : -D ≤ A) (hb : B ≤ 0)
    (hc : -D ≤ B) (hd : A ≤ 0)
    (lo : (u+w)*v-(u^2+w^2)/2 ≤ B-A)
    (hi : B-A ≤ (u+w)*v+(u^2+w^2)/2) :
    |v| ≤ (u+w)/2 + D/(u+w) := by
  have h := mul_nonneg hu hw
  rw [abs_le]
  constructor <;> field_simp <;> nlinarith

theorem fit {s r D : ℝ} (hs : 0 < s) (hr : s < r)
    (h : s/2+D/s ≤ r/2+D/r) : s/2+D/s < r := by
  have hp : 0 < r := by linarith
  field_simp at h
  have le : 2*D ≤ s*r := by
    by_contra! hf
    nlinarith [mul_pos (sub_pos.mpr hr) (sub_pos.mpr hf)]
  field_simp
  nlinarith

theorem oneMore {u w v A B D z I : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hs : 0 < u+w) (hg : u+w ≤ 1/16)
    (hn : D ≤ (u+w)/4) (ha : -D ≤ A) (hb : B ≤ 0)
    (hc : -D ≤ B) (hd : A ≤ 0)
    (lo : (u+w)*v-(u^2+w^2)/2 ≤ B-A)
    (hi : B-A ≤ (u+w)*v+(u^2+w^2)/2)
    (hz : -D ≤ z) (ht : z+v+1/2-I ≤ 0) : 1/5 ≤ I := by
  have hv := (abs_le.mp (straddle hu hw hs ha hb hc hd lo hi)).1
  have hh : D/(u+w) ≤ 1/4 := (div_le_iff₀ hs).mpr (by linarith)
  linarith

theorem cost {u w v A B D z I P E F : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hs : 0 < u+w) (hg : u+w ≤ 1/16)
    (hn : D ≤ (u+w)/4) (ha : -D ≤ A) (hb : B ≤ 0)
    (hc : -D ≤ B) (hd : A ≤ 0)
    (lo : (u+w)*v-(u^2+w^2)/2 ≤ B-A)
    (hi : B-A ≤ (u+w)*v+(u^2+w^2)/2)
    (hz : -D ≤ z) (ht : z+v+1/2-I ≤ 0)
    (hp : 0 ≤ P) (hf : P*I ≤ E-F) : P/5 ≤ E-F := by
  have h := oneMore hu hw hs hg hn ha hb hc hd lo hi hz ht
  linarith [mul_le_mul_of_nonneg_left h hp]

theorem prefixBound {x y : ℝ} (hx : x ≤ y) (hy : y ≤ x + 1) :
    0 ≤ (y-x)^2 ∧ (y-x)^2 ≤ 1 := by
  constructor <;> nlinarith

#print axioms straddle
#print axioms fit
#print axioms oneMore
#print axioms cost
#print axioms prefixBound
end Filter78.Cluster
end
