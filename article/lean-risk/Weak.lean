import Frame

namespace Periodic.Weak
noncomputable section
open Grid Frame Finset
set_option maxHeartbeats 1300000
variable {P F : Physical.Cells} {N : ℕ} {D : ℝ} {x z v : Path}

def joins (N : ℕ) (F : Physical.Cells) (z v : Path) :=
  ∀ i < N, Differentiable ℝ (F i) ∧ LipschitzWith 1 (deriv (F i)) ∧ F i 0 = z i ∧
    F i 1 = z (i+1) ∧ deriv (F i) 0 = v i ∧ deriv (F i) 1 = v (i+1)

def value (P F : Physical.Cells) (N : ℕ) :=
  ∑ i ∈ range N, Physical.mass P F i

def edge (P : Physical.Cells) (x z v : Path) (j : ℕ) :=
  Physical.incoming P x j * z j - x j * v j

theorem split (P : Physical.Cells) (x : Path) {i : ℕ} (hi : i < N) :
    tap P N x i = Physical.incoming P x i + (Physical.L (P i) + x i - x (i+1)) := by
  rw [tap,if_pos hi]
  cases i with
  | zero => simp [Physical.incoming]
  | succ i => simp [Physical.incoming,add_comm]

theorem one (hp : ∀ i < N, Continuous (P i)) (hf : joins N F z v)
    (x : Path) {i : ℕ} (hi : i < N) :
    Physical.mass P F i = tap P N x i * z i + Physical.error P F x i +
      edge P x z v (i+1) - edge P x z v i := by
  obtain ⟨hd,hl,h0,h1,d0,d1⟩ := hf i hi
  have ha : AbsolutelyContinuousOnInterval (F i) 0 1 :=
    (contDiff_one_iff_deriv.mpr ⟨hd,hl.continuous⟩).contDiffOn.absolutelyContinuousOnInterval
  have hb : AbsolutelyContinuousOnInterval (deriv (F i)) 0 1 :=
    hl.lipschitzOnWith.absolutelyContinuousOnInterval
  rw [Physical.mass,Physical.peano (hp i hi) (x i) (x (i+1)) ha hb,h0,h1,d0,d1,split P x hi]
  unfold edge Physical.error
  rw [Physical.incoming]
  ring

theorem identity (hp : ∀ i < N, Continuous (P i)) (hf : joins N F z v)
    (hx : Quartic.admits N x) :
    value P F N = (∑ i ∈ range N, Physical.error P F x i) +
      ∑ i ∈ range (N+1), tap P N x i * z i := by
  have h : ∀ m ≤ N, value P F m = (∑ i ∈ range m, Physical.error P F x i) +
      (∑ i ∈ range m, tap P N x i * z i) + edge P x z v m := by
    intro m hm
    induction m with
    | zero => simp [edge,Physical.incoming,hx.1,value]
    | succ i ih =>
      rw [value,sum_range_succ,sum_range_succ,sum_range_succ,one hp hf x hm]
      have h0 := ih (by omega)
      unfold value at h0
      rw [h0]
      ring
  have e : edge P x z v N = tap P N x N * z N := by
    rw [edge,tap,if_neg (lt_irrefl N),hx.2 N le_rfl]
    cases N with
    | zero => simp [Physical.incoming]
    | succ j => simp [Physical.incoming,hx.2 _ (le_refl _)]
  rw [h N le_rfl,e,sum_range_succ _ N]
  ring

theorem weak (hp : ∀ i < N, Continuous (P i)) (hf : joins N F z v)
    (hb : ∀ i ≤ N, -D ≤ z i ∧ z i ≤ 0) (hx : Quartic.admits N x) :
    value P F N ≤ J P N D x := by
  rw [identity hp hf hx,J,smooth,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    obtain ⟨_,hl,_⟩ := hf i (mem_range.mp hi)
    refine (le_abs_self _).trans (Physical.curvature (hp i (mem_range.mp hi)) _ _
      hl.lipschitzOnWith.absolutelyContinuousOnInterval ?_)
    intro t _
    simpa only [Real.norm_eq_abs,NNReal.coe_one] using
      (norm_deriv_le_of_lipschitz (x₀ := t) hl)
  · apply sum_le_sum
    intro i hi
    obtain ⟨hd,h0⟩ := hb i (Nat.le_of_lt_succ (mem_range.mp hi))
    rcases le_total (tap P N x i) 0 with h|h
    · rw [Risk.loss,max_eq_left (neg_nonneg.mpr h)]
      nlinarith only [mul_le_mul_of_nonpos_left hd h]
    · rw [Risk.loss,max_eq_right (neg_nonpos.mpr h),mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos h h0

#print axioms split
#print axioms one
#print axioms identity
#print axioms weak
end
end Periodic.Weak
