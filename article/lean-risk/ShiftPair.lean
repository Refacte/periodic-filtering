import ShiftCost

namespace Periodic.ShiftPair
noncomputable section
open Finset Grid Frame MatrixStep Quartic KKT ShiftCost
set_option maxHeartbeats 2000000
variable {P : Physical.Cells} {N : ℕ} {D : ℝ} {x y : Path}

def grad (P : Physical.Cells) (x y : Path) : Path :=
  fun j => gradient P x j + tilt y (j+1)

structure Pair (P : Physical.Cells) (N : ℕ) (D : ℝ) (x y u : Path) : Prop where
  ends : admits N x
  box : ∀ i ≤ N, y i - D ≤ u i ∧ u i ≤ y i
  active : ∀ i ≤ N, tap P N x i * u i =
    D * Risk.loss (tap P N x i) + tap P N x i * y i
  balance : ∀ i, 0 < i → i < N →
    u (i-1) + u (i+1) - 2*u i = B P x (i-1) + A P x i

theorem direction (N : ℕ) (x y u : Path) :
    HasDerivAt (fun t => linear N y (move N x u t))
      (∑ j ∈ range (N-1), tilt y (j+1) * u j) 0 := by
  have h := firstVariation (N:=N) (tilt y) (fun _ => 0) u
  simp only [zero_mul,add_zero,zero_add] at h
  rw [← h]
  apply HasDerivAt.fun_sum (A:=fun i t => tilt y i * move N x u t i)
  intro i _
  simpa only [one_mul] using
    ((((hasDerivAt_id' (0:ℝ)).mul_const (dir N u i)).const_add (x i)).const_mul (tilt y i))

theorem derivative (hp : ∀ i<N, Continuous (P i))
    (hq : ∀ i<N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (x y u : Path) :
    HasDerivAt (fun t => smooth P N (move N x u t) + linear N y (move N x u t))
      (∑ j ∈ range (N-1), grad P x y j * u j) 0 := by
  simp only [grad,add_mul,sum_add_distrib]
  exact (KKT.derivative hp hq x u).fun_add (direction N x y u)

theorem necessary (hp : ∀ i<N, Continuous (P i))
    (hq : ∀ i<N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (hx : admits N x)
    (hm : ∀ v, admits N v → price P N D y x ≤ price P N D y v) (u : Path) :
    0 ≤ (∑ j ∈ range (N-1), grad P x y j * u j) +
      D * (∑ i ∈ range (N+1), Separate.slope (tap P N x i)
        (∑ j ∈ range (N-1), T i j * u j)) := by
  apply Separate.direction (N+1) (tap P N x)
    (fun i => ∑ j ∈ range (N-1), T i j * u j) D (derivative hp hq x y u)
  intro t _
  have h0 : move N x u 0 = x := by ext i; simp [move]
  rw [h0,add_right_comm (smooth P N x),add_right_comm (smooth P N (move N x u t))]
  refine (hm _ (KKT.feasible hx u t)).trans_eq ?_
  unfold price J
  congr 3
  apply sum_congr rfl
  intro i hi
  have h : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact congrArg Risk.loss (action h x u t)

theorem attain (hn : 1 ≤ N) (hp : ∀ i<N, Continuous (P i))
    (hq : ∀ i<N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    (hD : 0 ≤ D) (hy : ∀ i, |y i| ≤ 1/32) :
    ∃ x u : Path, Pair P N D x y u := by
  obtain ⟨w,hw,hm⟩ := ShiftCost.minimum hn hD hp hy
  obtain ⟨z,hz,he⟩ := Separate.multipliers (N+1) (N-1) (tap P N w)
    (grad P w y) T hD (necessary hp hq hw hm)
  refine ⟨w,fun i => y i + z i,hw,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,b,_⟩ := hz i (by omega)
    exact ⟨by linarith,by linarith⟩
  · intro i hi
    rw [mul_add, (hz i (by omega)).2.2,add_comm]
  · intro i hi hiN
    have h : i-1 < N-1 := by omega
    have hf := he (i-1) h
    rw [MatrixStep.transpose h z,grad,gradient,tilt,show i-1+1=i by omega,
      show i-1+2=i+1 by omega] at hf
    linarith only [hf]

#print axioms direction
#print axioms derivative
#print axioms necessary
#print axioms attain
end
end Periodic.ShiftPair
