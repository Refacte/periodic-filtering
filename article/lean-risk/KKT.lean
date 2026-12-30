import MatrixStep
import SeparateSlope
import CellD
import ShapeCore
import Attain

namespace Periodic.KKT
noncomputable section
open Finset Grid Frame MatrixStep Quartic
set_option maxHeartbeats 2000000

def gradient (P : Physical.Cells) (x : Path) : Path := fun j => B P x j + A P x (j+1)
def move (N : ℕ) (x u : Path) (t : ℝ) : Path := fun i => x i + t * dir N u i

theorem feasible {N : ℕ} {x : Path} (hx : admits N x) (u : Path) (t : ℝ) :
    admits N (move N x u t) := by
  constructor
  · simp [move,dir,hx.1]
  · intro i hi
    simp [move,dir,hx.2 i hi,not_lt.mpr hi]

theorem derivative {N : ℕ} {P : Physical.Cells} (hp : ∀ i<N, Continuous (P i))
    (hq : ∀ i<N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (x u : Path) :
    HasDerivAt (fun t => smooth P N (move N x u t))
      (∑ j ∈ range (N-1), gradient P x j * u j) 0 := by
  unfold gradient
  rw [← firstVariation (N:=N) (A P x) (B P x) u]
  apply HasDerivAt.fun_sum (A:=fun i t => Physical.cost P (move N x u t) i)
  intro i hi
  have h := mem_range.mp hi
  exact CellD.change (hp i h) _ _ _ _ (ShapeCore.nonzero (hp i h) (hq i h) _ _)

/-- The directional test includes zero taps, where the penalty may have
a kink. Its derivative in each direction is taken from the right. -/
theorem necessary {N : ℕ} {D : ℝ} {P : Physical.Cells}
    (hp : ∀ i<N, Continuous (P i)) (hq : ∀ i<N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    {x : Path} (hx : admits N x)
    (hm : ∀ y, admits N y → J P N D x ≤ J P N D y) (u : Path) :
    0 ≤ (∑ j ∈ range (N-1), gradient P x j * u j) +
      D * (∑ i ∈ range (N+1), Separate.slope (tap P N x i)
        (∑ j ∈ range (N-1), T i j * u j)) := by
  apply Separate.direction (N+1) (tap P N x)
    (fun i => ∑ j ∈ range (N-1), T i j * u j) D (derivative hp hq x u)
  intro t _
  have h0 : move N x u 0 = x := by ext i; simp [move]
  rw [h0]
  refine (hm _ (feasible hx u t)).trans_eq ?_
  unfold J
  congr 2
  apply sum_congr rfl
  intro i hi
  have h : i ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hi)
  exact congrArg Risk.loss (action h x u t)

/-- Stationarity and complementary slackness for the actual finite
cost at every nonnegative width. Both endpoint taps are included. -/
theorem pair {N : ℕ} {D : ℝ} (hD : 0 ≤ D) {P : Physical.Cells}
    (hp : ∀ i<N, Continuous (P i)) (hq : ∀ i<N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    {x : Path} (hx : admits N x) (hm : ∀ y, admits N y → J P N D x ≤ J P N D y) :
    ∃ z, Stationary P N D x z := by
  obtain ⟨z,hz,he⟩ := Separate.multipliers (N+1) (N-1) (tap P N x)
    (gradient P x) T hD (necessary hp hq hx hm)
  refine ⟨z,hx,?_,?_,?_⟩
  · intro i hi
    have hh := hz i (by omega)
    exact ⟨hh.1,hh.2.1⟩
  · exact fun i hi => (hz i (by omega)).2.2
  · intro i hi hiN
    have h : i-1 < N-1 := by omega
    have hf := he (i-1) h
    rw [MatrixStep.transpose h z,gradient,show i-1+1=i by omega,
      show i-1+2=i+1 by omega] at hf
    linarith only [hf]

theorem exists_pair {N : ℕ} (hn : 1 ≤ N) {D : ℝ} (hD : 0 ≤ D) {P : Physical.Cells}
    (hp : ∀ i<N, Continuous (P i)) (hq : ∀ i<N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) :
    ∃ x z, Stationary P N D x z := by
  obtain ⟨x,hx,hm⟩ := Attain.minimum hn hD hp
  exact ⟨x,pair hD hp hq hx hm⟩

#print axioms feasible
#print axioms derivative
#print axioms necessary
#print axioms pair
#print axioms exists_pair
end
end Periodic.KKT
