import KKT

namespace Periodic.Weighted
noncomputable section
open Grid Frame Quartic
set_option maxHeartbeats 1600000

variable {P : Physical.Cells} {N : ℕ} {D : Path}

def price (P : Physical.Cells) (N : ℕ) (D x : Path) :=
  smooth P N x + ∑ i ∈ Finset.range (N+1), Risk.loss (D i * tap P N x i)

structure Pair (P : Physical.Cells) (N : ℕ) (D x z : Path) : Prop where
  ends : admits N x
  box : ∀ i ≤ N, -D i ≤ z i ∧ z i ≤ 0
  active : ∀ i ≤ N, tap P N x i * z i = Risk.loss (D i * tap P N x i)
  balance : ∀ i, 0 < i → i < N →
    z (i-1) + z (i+1) - 2*z i = B P x (i-1) + A P x i

theorem scale {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : Risk.loss (a*b) = a*Risk.loss b := by
  rw [Risk.loss,Risk.loss,mul_max_of_nonneg _ _ ha,mul_zero,mul_neg]

theorem continuous_objective (hp : ∀ i < N, Continuous (P i)) (D : Path) :
    Continuous (price P N D) := by
  unfold price smooth
  refine Continuous.add (continuous_finset_sum _ fun i hi => Attain.continuous_cost P i
    (hp i (Finset.mem_range.mp hi))) (continuous_finset_sum _ ?_)
  intro i _
  have h : Continuous (fun x : Path => tap P N x i) := by
    unfold tap
    by_cases h : i < N <;> by_cases h' : 0 < i <;> simp only [h,h',if_true,if_false] <;> fun_prop
  exact ((continuous_const.mul h).neg).max continuous_const

theorem single (P : Physical.Cells) (x : Path) {i : ℕ} (hi : i < N) :
    Physical.cost P x i ≤ price P N D x := by
  unfold price smooth
  apply le_add_of_le_of_nonneg
  · exact Finset.single_le_sum (f:=Physical.cost P x) (fun j _ =>
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)) (Finset.mem_range.mpr hi)
  · exact Finset.sum_nonneg (fun j _ => (Risk.loss_bounds _).1)

theorem coercive (hp : ∀ i < N, Continuous (P i)) 
    (x : Path) (hx : price P N D x ≤ price P N D 0) {i : ℕ} (hi : i < N) :
    |x i| ≤ 8 * price P N D 0 := by
  have hc : Continuous (Physical.kernel (P i) 0 0) :=
    continuous_iff_continuousAt.mpr fun t => (Physical.kernel_deriv (hp i hi) 0 0 t).continuousAt
  have h := Local.left_chord hc (x i) (x (i+1))
  have h₁ := single (D:=D) P x hi
  have h₂ := single (D:=D) P 0 hi
  rw [Physical.by_height] at h₁ h₂
  change Local.normCell (Physical.kernel (P i) 0 0) (x i) (x (i+1)) ≤ _ at h₁
  change Local.normCell (Physical.kernel (P i) 0 0) 0 0 ≤ _ at h₂
  linarith only [h,h₁,h₂,hx]

/-- Every point no more expensive than the zero trial lies in a closed
product of bounded intervals, with the prescribed coordinates pinned. -/
theorem minimum {N : ℕ} (_hN : 1 ≤ N) (D : Path) 
    {P : Physical.Cells} (hp : ∀ i < N, Continuous (P i)) :
    ∃ x : Path, admits N x ∧ ∀ y, admits N y → price P N D x ≤ price P N D y := by
  let b := 8 * price P N D 0
  let box (i : ℕ) := if i = 0 ∨ N ≤ i then Set.Icc (0:ℝ) 0 else Set.Icc (-b) b
  have cm : IsCompact (Set.univ.pi box) := by
    apply isCompact_univ_pi
    intro i
    unfold box
    split <;> exact isCompact_Icc
  have inside (x : Path) (ha : admits N x) (h : price P N D x ≤ price P N D 0) :
      x ∈ Set.univ.pi box := by
    intro i _
    by_cases e : i = 0 ∨ N ≤ i
    · have h₀ : x i = 0 := by
        rcases e with rfl|hi
        · exact ha.1
        · exact ha.2 i hi
      simp [box,e,h₀]
    · rw [show box i = Set.Icc (-b) b from if_neg e]
      exact abs_le.mp (coercive hp x h (show i < N by omega))
  have hz := inside 0 ⟨rfl,fun _ _ => rfl⟩ le_rfl
  obtain ⟨x,hx,hm⟩ := cm.exists_isMinOn ⟨_,hz⟩ (continuous_objective hp D).continuousOn
  have ends (i : ℕ) (e : i = 0 ∨ N ≤ i) : x i = 0 := by
    have hh := hx i (Set.mem_univ _)
    rw [show box i = Set.Icc 0 0 from if_pos e] at hh
    exact le_antisymm hh.2 hh.1
  refine ⟨x,⟨ends 0 (Or.inl rfl),fun i hi => ends i (Or.inr hi)⟩,?_⟩
  intro y hy
  rcases le_total (price P N D y) (price P N D 0) with h|h
  · exact hm (inside y hy h)
  · exact (hm hz).trans h

open Finset KKT MatrixStep
theorem pair (hp : ∀ i<N, Continuous (P i))
    (hq : ∀ i<N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    (hD : ∀ i, 0 ≤ D i) {x : Path} (hx : admits N x)
    (hm : ∀ y, admits N y → price P N D x ≤ price P N D y) :
    ∃ z, Pair P N D x z := by
  let U (i j : ℕ) := D i*T i j
  let b (i : ℕ) := D i * tap P N x i
  have hh (u : Path) : 0 ≤ (∑ j ∈ range (N-1), gradient P x j * u j) +
      1 * (∑ i ∈ range (N+1), Separate.slope (b i) (∑ j ∈ range (N-1), U i j * u j)) := by
    apply Separate.direction (N+1) b _ 1 (KKT.derivative hp hq x u)
    intro t _
    have h0 : move N x u 0 = x := by ext i; simp [move]
    rw [h0,one_mul,one_mul]
    refine (hm _ (KKT.feasible hx u t)).trans_eq ?_
    unfold price
    congr 1
    apply sum_congr rfl
    intro i hi
    have h : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
    unfold U b move
    rw [action h x u t]
    simp_rw [mul_assoc,← Finset.mul_sum]
    congr 1
    ring
  obtain ⟨y,hy,he⟩ := Separate.multipliers (N+1) (N-1) b (gradient P x) U zero_le_one hh
  let z : Path := fun i => D i * y i
  refine ⟨z,hx,?_,?_,?_⟩
  · intro i hi
    have h := hy i (by omega)
    unfold z
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 (hD i)],mul_nonpos_of_nonneg_of_nonpos (hD i) h.2.1⟩
  · intro i hi
    have h := (hy i (by omega)).2.2
    unfold b at h
    unfold z
    linarith only [h]
  · intro i hi hiN
    have h : i-1 < N-1 := by omega
    have hf := he (i-1) h
    have eq (k : ℕ) : y k * U k (i-1) = z k * T k (i-1) := by unfold U z; ring
    simp_rw [eq] at hf
    rw [MatrixStep.transpose h z,gradient,show i-1+1=i by omega,show i-1+2=i+1 by omega] at hf
    linarith only [hf]

#print axioms scale
#print axioms continuous_objective
#print axioms single
#print axioms coercive
#print axioms minimum
#print axioms pair
end
end Periodic.Weighted

