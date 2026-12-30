import EscapeCut
import EscapeBisect
import EscapeScaleGrid
namespace Periodic.EscapeSolve
noncomputable section
open Periodic.EscapeLimit Periodic.EscapeExp Periodic.EscapeDecision
open Periodic.EscapeCut Periodic.EscapeScaleGrid Periodic.EscapeBisect
set_option maxHeartbeats 1000000
variable {s k D b : ℕ} {W T : ℝ}

def oracle (T : ℝ) (D s k τ V : ℕ) :=
  test V (2^precision D s) k τ (threshold (2^s*T) D (precision D s)) s

def solve (T : ℝ) (D s k τ : ℕ) : ℝ × ℝ :=
  output (oracle T D s k τ) (precision D s + head T) (mesh (precision D s)) (mesh D)

theorem comparison (hk : 0 < k) (hs : 0 < s) (hD : 7 ≤ D)
    (hW : 0 < W) (ht : G W = T) (ha : (D:ℝ) ≤ 2^s*T) (τ V : ℕ) :
    if oracle T D s k τ V then W ≤ V*mesh (precision D s)
    else V*mesh (precision D s)-6*mesh (precision D s) ≤ (1+128*mesh D)*W := by
  have h := verdict hD (precision_ge D s) hk hs τ hW (by rw [ht]) ha V
  have he : V*mesh (precision D s) = (V:ℝ)/2^precision D s := by
    unfold mesh
    ring
  rw [he]
  exact h

/-- Certified bisection with the actual cut, accumulator, adaptive stride,
integer interpolation, negative floor and six-unit lower correction. -/
theorem guarantee (hk : 0 < k) (hs : 0 < s) (hD : 7 ≤ D)
    (hW : 0 < W) (ht : G W = T) (ha : (D:ℝ) ≤ 2^s*T) (τ : ℕ) :
    let b := solve T D s k τ
    0 < b.1 ∧ b.1 ≤ W ∧ W ≤ b.2 ∧ b.2 ≤ (1+256*mesh D)*b.1 :=
  bracket _ _ (mesh_small hD) (mesh_bounds _).1 (radius hs hW ht hD ha) hW
    (cap hW ht _) (comparison hk hs hD hW ht ha τ)

/-- Main ordinary-size branch, allowing any positive stride parameter and
any threshold for the fallback to single updates. -/
theorem accuracy (hk : 0 < k) (hs : 0 < s) (hW : 0 < W) (ht : G W = T)
    (ha : (b:ℝ)+16 ≤ 2^s*T) (τ : ℕ) :
    let r := solve T (b+16) s k τ
    0 < r.1 ∧ r.1 ≤ W ∧ W ≤ r.2 ∧ r.2/r.1 ≤ 1+1/(2:ℝ)^b := by
  have h := guarantee (D := b+16) hk hs (by omega) hW ht (by push_cast; exact ha) τ
  obtain ⟨hl,hw,hu,hq⟩ := h
  exact ⟨hl,hw,hu,(div_le_iff₀ hl).mpr (hq.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (relative b)) hl.le))⟩

theorem inverse (hk : 0 < k) (hs : 0 < s) (hT : 0 < T)
    (ha : (b:ℝ)+16 ≤ 2^s*T) (τ : ℕ) :
    let r := solve T (b+16) s k τ
    ∃! W, 0 < W ∧ G W = T ∧ 0 < r.1 ∧ r.1 ≤ W ∧ W ≤ r.2 ∧ r.2/r.1 ≤ 1+1/(2:ℝ)^b := by
  obtain ⟨W,⟨hw,ht⟩,uniq⟩ := EscapeCertificate.inverse_unique hT.le
  have hpos : 0 < W := by
    apply lt_of_le_of_ne hw
    intro e
    subst W
    rw [EscapeContinuity.zero] at ht
    exact hT.ne ht
  exact ⟨W,⟨hpos,ht,accuracy hk hs hpos ht ha τ⟩,fun y hy => uniq y ⟨hy.1.le,hy.2.1⟩⟩

#print axioms comparison
#print axioms guarantee
#print axioms accuracy
#print axioms inverse
end
end Periodic.EscapeSolve
