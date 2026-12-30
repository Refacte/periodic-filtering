import Mathlib.Analysis.Real.Pi.Bounds
import GridRatio
import InverseDyadic
namespace Periodic.GridJoined
noncomputable section
open InverseIteration GridSize GridSchedule GridRatio InverseBox GridBudget Real
set_option maxHeartbeats 1200000
variable {J N b p D : ℕ} {x y v t : ℝ}

theorem size (J b : ℕ) : 70 ≤ length J b := by
  unfold length phase
  omega

theorem circle (hD : good J b D) (hx : |x-π| ≤ 32*unit D) :
    3 ≤ x-32*unit D ∧ x-32*unit D ≤ π ∧ π ≤ x+32*unit D ∧
    x+32*unit D-(x-32*unit D) ≤ unit b/64 := by
  obtain ⟨a,b'⟩ := abs_le.mp hx
  have ht := hD.2.2.2
  have hπ : 3.1 < π := by linarith [Real.pi_gt_d2]
  constructor
  · linarith only [a,ht,unit_le b,hπ]
  · exact ⟨by linarith,by linarith,by linarith⟩

theorem residual (hD : good J b D) (N' : length J b = N) (hp : phase J b = p) :
    unit p/128 + (amount J N D:ℝ)*unit D ≤ unit p/16 := by
  subst p N
  linarith only [hD.2.1,unit_pos (phase J b)]

theorem interval {y : ℕ → ℝ} (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2)
    (hj : 20 ≤ J) (he : EscapeLimit.G v = t/2^J)
    (hN : length J b = N) (hp : phase J b = p) (hL : 32*N ≤ J)
    (hD : good J b D) (hx : |x-π| ≤ 32*unit D)
    (hinit : y 0 = J)
    (hs : ∀ i < repeats J N p, |y (i+1)-2*π/√v| ≤
      ratio J N * |y i - 2*π/√v| + (unit p/128 + (amount J N D:ℝ)*unit D)) :
    let r := repeats J N p
    let l := value (x-32*unit D) (y r+unit p)
    let u := value (x+32*unit D) (y r-unit p)
    0 < l ∧ l ≤ v ∧ v ≤ u ∧ u/l ≤ 1+unit b := by
  have h₂ : 2 ≤ N := by have := size J b; omega
  obtain ⟨a,c,d,e⟩ := circle hD hx
  obtain ⟨f,g,h⟩ := estimates (p := p) h₂ hL
  have w := GridSchedule.need (b := b) hj
  rw [hp] at w
  exact InverseDyadic.iterate hv ht ht' hj he hinit.ge (by linarith only [hinit])
    f g (residual hD hN hp) hs h w a c d e

#print axioms size
#print axioms circle
#print axioms residual
#print axioms interval
end
end Periodic.GridJoined
