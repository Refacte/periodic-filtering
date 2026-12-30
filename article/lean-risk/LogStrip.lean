import PairForce
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Periodic.LogStrip
noncomputable section
set_option maxHeartbeats 1800000

def Between (a b c : ℝ) : Prop := (a ≤ b ∧ b ≤ c) ∨ (c ≤ b ∧ b ≤ a)

theorem join {y z u w v : ℝ}
    (left : 0 ≤ (v-w)*(y-z)) (right : (u-w)*(y-z) ≤ 0)
    (tie : y=z → v=w) : Between u w v := by
  rcases lt_trichotomy y z with h|h|h
  · have a : v-w ≤ 0 := nonpos_of_mul_nonneg_left left (by linarith)
    have b : 0 ≤ u-w := nonneg_of_mul_nonpos_left right (by linarith)
    exact Or.inr ⟨by linarith, by linarith⟩
  · rw [tie h]
    rcases le_total u w with a|a
    · exact Or.inl ⟨a, le_rfl⟩
    · exact Or.inr ⟨le_rfl, a⟩
  · have a : 0 ≤ v-w := nonneg_of_mul_nonneg_left left (by linarith)
    have b : u-w ≤ 0 := nonpos_of_mul_nonpos_left right (by linarith)
    exact Or.inl ⟨by linarith,by linarith⟩

def gap (x y : ℝ) : ℝ := |Real.log x - Real.log y|

theorem transfer {x y z B : ℝ} (hx : 0 < x) (hz : 0 < z)
    (a : x ≤ B) (b : z ≤ B) (f : Between x y z) :
    (0 < y ∧ y ≤ B) ∧ gap x y ≤ gap x z := by
  unfold gap
  rcases f with ⟨s,t⟩|⟨s,t⟩
  · have k := hx.trans_le s
    have m := Real.log_le_log hx s
    have n := Real.log_le_log k t
    exact ⟨⟨k,t.trans b⟩,by rw [abs_of_nonpos (by linarith : Real.log x-Real.log y ≤ 0),
      abs_of_nonpos (by linarith : Real.log x-Real.log z ≤ 0)];linarith⟩
  · have k := hz.trans_le s
    have m := Real.log_le_log hz s
    have n := Real.log_le_log k t
    exact ⟨⟨k,t.trans a⟩,by rw [abs_of_nonneg (by linarith : 0 ≤ Real.log x-Real.log y),
      abs_of_nonneg (by linarith : 0 ≤ Real.log x-Real.log z)];linarith⟩

theorem absolute {x y M : ℝ} (hx : 0 < x) (hy : 0 < y) (a : x ≤ M) (b : y ≤ M) :
    |x-y| ≤ M*gap x y := by
  have aux (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (h : v ≤ u) (k : u ≤ M) :
      u-v ≤ M*|Real.log u-Real.log v| := by
    have r := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at r
    have f := (le_div_iff₀ hu).mp (show Real.log v-Real.log u+1 ≤ v/u by linarith)
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv h))]
    exact le_trans (by nlinarith only [f] : u-v ≤ u*(Real.log u-Real.log v))
      (mul_le_mul_of_nonneg_right k (sub_nonneg.mpr (Real.log_le_log hv h)))
  unfold gap
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux x y hx hy h a
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub,abs_sub_comm]
    exact aux y x hy hx h b

#print axioms join
#print axioms transfer
#print axioms absolute
end
end Periodic.LogStrip
