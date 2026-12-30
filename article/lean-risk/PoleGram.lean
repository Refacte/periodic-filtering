import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace Periodic.PoleGram
noncomputable section
open Finset
set_option maxHeartbeats 1300000

theorem series (n : ℕ) :
    (∑ k ∈ range n, (1/4:ℝ)^k) ≤ 4/3 - (4/3:ℝ)*(1/4:ℝ)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linarith

variable {n : ℕ}

theorem side (s : Finset (Fin n)) (f : Fin n → ℕ)
    (hf : ∀ i ∈ s, 0 < f i ∧ f i ≤ n) (hi : Set.InjOn f ↑s) :
    ∑ i ∈ s, (1/4:ℝ)^f i ≤ 1/3 := by
  have sub : s.image f ⊆ (range (n+1)).erase 0 := by
    intro i h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact mem_erase.mpr ⟨(hf a ha).1.ne',mem_range.mpr (Nat.lt_succ_of_le (hf a ha).2)⟩
  rw [← sum_image hi]
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans ?_
  rw [sum_erase_eq_sub (mem_range.mpr (Nat.zero_lt_succ n)),pow_zero]
  linarith [series (n+1),show 0 ≤ (1/4:ℝ)^(n+1) by positivity]

variable {ι : Type*} [Fintype ι]

theorem rank (V : Matrix (Fin n) ι ℝ)
    (diag : ∀ i, (V * V.transpose) i i = 1)
    (off : ∀ i j : Fin n, i < j → ‖(V * V.transpose) i j‖ ≤ (1/4:ℝ)^(j.val-i.val)) :
    n ≤ Fintype.card ι := by
  let M := V * V.transpose
  have sym (i j : Fin n) : M i j = M j i := by
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply]
    exact sum_congr rfl (fun _ _ => mul_comm _ _)
  have hdet : M.det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    have hm : M i i = 1 := diag i
    rw [hm,norm_one,← sum_filter_add_sum_filter_not (univ.erase i) (fun j => i < j)]
    have l : ∑ j ∈ (univ.erase i).filter (fun j => i < j), ‖M i j‖ ≤ 1/3 := by
      refine (sum_le_sum (fun j hj => off i j (mem_filter.mp hj).2)).trans ?_
      apply side _ (fun j => j.val-i.val)
      · intro j hj
        have h := (mem_filter.mp hj).2
        omega
      · intro a ha b hb hab
        have h := (mem_filter.mp ha).2
        have h' := (mem_filter.mp hb).2
        change a.val-i.val = b.val-i.val at hab
        omega
    have r : ∑ j ∈ (univ.erase i).filter (fun j => ¬ i < j), ‖M i j‖ ≤ 1/3 := by
      have hlt (j : Fin n) (hj : j ∈ (univ.erase i).filter (fun j => ¬ i < j)) : j < i :=
        lt_of_le_of_ne (not_lt.mp (mem_filter.mp hj).2) (mem_erase.mp (mem_filter.mp hj).1).1
      refine (sum_le_sum (fun j hj => (congrArg norm (sym i j)).le.trans
        (off j i (hlt j hj)))).trans ?_
      apply side _ (fun j => i.val-j.val)
      · intro j hj
        have h := hlt j hj
        omega
      · intro a ha b hb hab
        have h := hlt a ha
        have h' := hlt b hb
        change i.val-a.val = i.val-b.val at hab
        omega
    linarith only [l,r]
  have hr := M.rank_of_isUnit (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet))
  rw [Fintype.card_fin] at hr
  exact hr.symm.trans_le ((V.rank_mul_le_left V.transpose).trans V.rank_le_card_width)

#print axioms series
#print axioms side
#print axioms rank
end
end Periodic.PoleGram
