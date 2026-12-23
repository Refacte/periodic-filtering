import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

noncomputable section
namespace Filter77.Brake
set_option maxHeartbeats 500000

theorem peak {b v s : ℝ} (ha : 0 < v^2/2-b)
    (h : -b+s*v-s^2/2 ≤ 0) :
    0 < v^2/2-b ∧ v^2/2-b ≤ (s-v)^2/2 := by
  constructor <;> nlinarith

theorem returnZero {q L M : ℝ} (he : L^2 = q^2/2-M) :
    M-(q-L)^2/2-(q-L)*L+L^2/2=0 := by nlinarith

theorem speed {q L M v V : ℝ} (hp : 0 ≤ L) (hu : 2*L ≤ q)
    (hv : 0 ≤ v) (hb : M ≤ v^2/2) (he : L^2=q^2/2-M)
    (hc : v ≤ V) : 0 ≤ q-2*L ∧ q-2*L ≤ V := by
  have p : (q-2*L)^2 ≤ 2*M := by
    nlinarith [mul_nonneg hp (show 0 ≤ 2*q-3*L by linarith)]
  constructor
  · linarith
  by_contra! h
  nlinarith

theorem gentle {q M k : ℝ} (h : k*q^2=4*M)
    (hl : 0 < M) (hu : 4*M ≤ q^2) :
    0 ≤ k ∧ k ≤ 1 ∧ M-k*(q/2)^2=0 := by
  refine ⟨?_,?_,?_⟩
  · by_contra! hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg q)]
  · by_contra! hc
    nlinarith [mul_pos (show 0 < k-1 by linarith) (show 0 < q^2 by linarith)]
  · nlinarith

theorem earlyPhase {r s D : ℝ} (hr : 3/4 ≤ r) (hs : r ≤ s)
    (hd : D ≤ 1/8) : 0 ≤ (s-r)*(s*r-2*D) := by
  exact mul_nonneg (by linarith) (by nlinarith)

theorem eighth {H p : ℝ} (hh : 2 ≤ H) (hp : 1/4 ≤ p) :
    H/8 ≤ H-2+p := by linarith

theorem switchGap {r s : ℝ} (hr : 0 ≤ r)
    (hw : 0 ≤ s-r) : 0 ≤ s^2-r^2 := by nlinarith

#print axioms peak
#print axioms returnZero
#print axioms speed
#print axioms gentle
#print axioms earlyPhase
#print axioms eighth
#print axioms switchGap
end Filter77.Brake
end
