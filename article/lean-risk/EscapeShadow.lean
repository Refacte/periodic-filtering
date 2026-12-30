import EscapeLimit
namespace Periodic.EscapeShadow
noncomputable section
open Periodic.EscapeOrbit Periodic.EscapeLimit
set_option maxHeartbeats 1000000
variable {v δ x y : ℝ} {i l : ℕ}

theorem advance (hv : 6*δ ≤ v) (hδ : 0 ≤ δ)
    (hx : yval (v-6*δ) i ≤ x) (hx' : x ≤ yval v i) (l : ℕ) :
    yval (v-6*δ) (i+l) ≤ (f v)^[l] x ∧ (f v)^[l] x ≤ yval v (i+l) := by
  induction l with
  | zero => exact ⟨hx,hx'⟩
  | succ l ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply', yval, yval]
    have h := (positive (sub_nonneg.mpr hv) (i+l)).1
    have a := pow_le_pow_left₀ h ih.1 2
    have b := pow_le_pow_left₀ (h.trans ih.1) ih.2 2
    unfold f at *
    constructor <;> linarith

/-- The last exact step pays for the full downward rounding budget of the block. -/
theorem block (hv : 6*δ ≤ v) (hδ : 0 ≤ δ)
    (hx : yval (v-6*δ) i ≤ x) (hx' : x ≤ yval v i)
    (hy : (f v)^[l+1] x - 3*δ ≤ y) (hy' : y ≤ (f v)^[l+1] x) :
    yval (v-6*δ) (i+l+1) ≤ y ∧ y ≤ yval v (i+l+1) := by
  obtain ⟨a,b⟩ := advance hv hδ hx hx' l
  have h := (positive (sub_nonneg.mpr hv) (i+l)).1
  have ha := pow_le_pow_left₀ h a 2
  have hb := pow_le_pow_left₀ (h.trans a) b 2
  rw [Function.iterate_succ_apply'] at hy hy'
  rw [yval, yval]
  unfold f at *
  constructor <;> linarith

/-- Variable block lengths, including single steps. The same parameter interval
works at all boundaries regardless of the number of blocks. -/
theorem chain (hv : 6*δ ≤ v) (hδ : 0 ≤ δ) (L N : ℕ → ℕ) (Y : ℕ → ℝ)
    (hn : N 0 = 0) (hy : Y 0 = 0)
    (step : ∀ j, N (j+1) = N j + L j + 1)
    (rounding : ∀ j, (f v)^[L j+1] (Y j) - 3*δ ≤ Y (j+1) ∧
      Y (j+1) ≤ (f v)^[L j+1] (Y j)) (j : ℕ) :
    yval (v-6*δ) (N j) ≤ Y j ∧ Y j ≤ yval v (N j) := by
  induction j with
  | zero => simp [hn,hy,yval]
  | succ j ih =>
    rw [step]
    exact block hv hδ ih.1 ih.2 (rounding j).1 (rounding j).2

#print axioms advance
#print axioms block
#print axioms chain
end
end Periodic.EscapeShadow
