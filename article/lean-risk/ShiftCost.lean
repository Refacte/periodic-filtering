import KKT

namespace Periodic.ShiftCost
noncomputable section
open Finset Grid Frame Quartic
set_option maxHeartbeats 1700000
variable {N : ℕ} {P : Physical.Cells} {D : ℝ} {y : Path}

/-- The transposed observation price at an interior knot. -/
def tilt (y : Path) (i : ℕ) : ℝ := 2*y i - y (i-1) - y (i+1)

def linear (N : ℕ) (y x : Path) : ℝ := ∑ i ∈ range N, tilt y i * x i

def price (P : Physical.Cells) (N : ℕ) (D : ℝ) (y x : Path) : ℝ :=
  J P N D x + linear N y x

theorem bound (hy : ∀ i, |y i| ≤ 1/32) (i : ℕ) : |tilt y i| ≤ 1/8 := by
  unfold tilt
  obtain ⟨a,b⟩ := abs_le.mp (hy i)
  obtain ⟨c,d⟩ := abs_le.mp (hy (i-1))
  obtain ⟨e,f⟩ := abs_le.mp (hy (i+1))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cell (hy : ∀ i, |y i| ≤ 1/32) (x : Path) (i : ℕ)
    (hc : Continuous (P i)) :
    |x i| / 8 ≤ Physical.cost P x i + Physical.cost P 0 i + tilt y i*x i := by
  have hk : Continuous (Physical.kernel (P i) 0 0) :=
    continuous_iff_continuousAt.mpr fun t => (Physical.kernel_deriv hc 0 0 t).continuousAt
  have h := Local.left_chord hk (x i) (x (i+1))
  have hl : -(1/8*|x i|) ≤ tilt y i*x i := by
    apply (neg_le_neg (mul_le_mul_of_nonneg_right (bound hy i) (abs_nonneg (x i)))).trans
    rw [← abs_mul]
    exact neg_abs_le _
  rw [Physical.by_height,Physical.by_height]
  change _ ≤ Local.normCell (Physical.kernel (P i) 0 0) (x i) (x (i+1)) +
    Local.normCell (Physical.kernel (P i) 0 0) 0 0 + _
  linarith only [h,hl]

theorem continuity (hp : ∀ i < N, Continuous (P i)) (D : ℝ) (y : Path) :
    Continuous (price P N D y) := by
  exact (Attain.continuous_objective hp D).add
    (continuous_finset_sum _ fun i _ => continuous_const.mul (continuous_apply i))

theorem coercive (hp : ∀ i < N, Continuous (P i)) (hD : 0 ≤ D)
    (hy : ∀ i, |y i| ≤ 1/32)
    (x : Path) (hx : price P N D y x ≤ price P N D y 0) {i : ℕ} (hi : i < N) :
    |x i| ≤ 16 * J P N D 0 := by
  have h : |x i| / 8 ≤ smooth P N x + smooth P N 0 + linear N y x := by
    unfold smooth linear
    rw [← sum_add_distrib,← sum_add_distrib]
    apply le_trans (single_le_sum (f:=fun k => |x k|/8)
      (fun k _ => by positivity) (mem_range.mpr hi))
    exact sum_le_sum fun k hk => cell hy x k (hp k (mem_range.mp hk))
  have hs (u : Path) : smooth P N u ≤ J P N D u :=
    le_add_of_nonneg_right (mul_nonneg hD (sum_nonneg fun _ _ => (Risk.loss_bounds _).1))
  have hz : linear N y 0 = 0 := by simp [linear]
  unfold price at hx
  linarith only [h,hs x,hs 0,hx,hz]

theorem minimum {N : ℕ} (_hN : 1 ≤ N) {D : ℝ} (hD : 0 ≤ D)
    {P : Physical.Cells} (hp : ∀ i < N, Continuous (P i))
    (hy : ∀ i, |y i| ≤ 1/32) :
    ∃ x : Path, admits N x ∧ ∀ v, admits N v → price P N D y x ≤ price P N D y v := by
  let b := 16 * J P N D 0
  let box (i : ℕ) := if i = 0 ∨ N ≤ i then Set.Icc (0:ℝ) 0 else Set.Icc (-b) b
  have cm : IsCompact (Set.univ.pi box) := by
    apply isCompact_univ_pi
    intro i
    unfold box
    split <;> exact isCompact_Icc
  have inside (x : Path) (ha : admits N x) (h : price P N D y x ≤ price P N D y 0) :
      x ∈ Set.univ.pi box := by
    intro i _
    by_cases e : i = 0 ∨ N ≤ i
    · have h₀ : x i = 0 := by
        rcases e with rfl|hi
        · exact ha.1
        · exact ha.2 i hi
      simp [box,e,h₀]
    · rw [show box i = Set.Icc (-b) b from if_neg e]
      exact abs_le.mp (coercive hp hD hy x h (show i < N by omega))
  have hz := inside 0 ⟨rfl,fun _ _ => rfl⟩ le_rfl
  obtain ⟨x,hx,hm⟩ := cm.exists_isMinOn ⟨_,hz⟩ (continuity hp D y).continuousOn
  have ends (i : ℕ) (e : i = 0 ∨ N ≤ i) : x i = 0 := by
    have hh := hx i (Set.mem_univ _)
    rw [show box i = Set.Icc 0 0 from if_pos e] at hh
    exact le_antisymm hh.2 hh.1
  refine ⟨x,⟨ends 0 (Or.inl rfl),fun i hi => ends i (Or.inr hi)⟩,?_⟩
  intro v hv
  rcases le_total (price P N D y v) (price P N D y 0) with h|h
  · exact hm (inside v hv h)
  · exact (hm hz).trans h

#print axioms bound
#print axioms cell
#print axioms continuity
#print axioms coercive
#print axioms minimum
end
end Periodic.ShiftCost
