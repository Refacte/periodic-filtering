import PeakCycle
import PeakPoint
import RateFloor
namespace Periodic.PeakCount
noncomputable section
open PeakBase RateTransfer RateWidth Real
set_option maxHeartbeats 2500000

/-- Normalized local data for k=n+1 active lags. -/
structure Record (n : ℕ) (X d : ℕ → ℝ) : Prop where
  zero : ∃ e y : ℝ, 0 ≤ e ∧ e ≤ 0.312 ∧ e*(1-e)^2 ≤ y ∧
    y ≤ cap n*(1.03*b n) ∧ X 0 ≤ 2*e
  knots : ∀ i < n, PeakPoint.Site (n-(i+1)) (X i) (X (i+1)) (d (i+1))
  last : 0.0003 ≤ X n + d (n+1)

theorem pass {n : ℕ} {X d : ℕ → ℝ} (a : Record n X d) : PeakCycle.Pass n X d := by
  obtain ⟨e,y,h₁,h₂,h₃,h₄,h₅⟩ := a.zero
  exact ⟨PeakHigh.start h₁ h₂ h₃ h₄ h₅,fun i hi => PeakPoint.result (a.knots i hi),a.last⟩

variable {D B C : ℝ} {k : ℕ}

/-- The construction supplies a record for each positive count up to
B. If all its listed depths exceed D, that count is attainable. -/
def Family (B C D : ℝ) := ∀ n : ℕ, ↑(n+1:ℕ) ≤ B →
  ∃ X d, Record n X d ∧ ((∀ i ≤ n, D < d (i+1)) → ↑(n+1:ℕ) ≤ C)

theorem affordable (hp : 0 < D) (hu : D ≤ 1/2) (a : Family B C D)
    (hk : 0 < k) (hb : (k:ℝ) ≤ B) (h : 1+(k:ℝ) ≤ width D) : (k:ℝ) ≤ C := by
  cases k with
  | zero => omega
  | succ n =>
    obtain ⟨X,d,w,g⟩ := a n hb
    have e := fromLog hp hu h
    rw [show (1:ℝ)+↑(n+1:ℕ) = ↑(n+2:ℕ) by push_cast;ring,rpow_natCast] at e
    exact g (fun _ hi => PeakCycle.active (pass w) e hi)

theorem two (hp : 0 < D) (hu : D ≤ 1/2) (hc : 0 ≤ C) (a : Family B C D) :
    min B (width D) - 2 < C := by
  rw [show (2:ℝ) = 1+1 by norm_num]
  apply RateFloor.rounding hc (by norm_num) (by norm_num)
  intro j hj hb hl
  rw [one_mul] at hl hb ⊢
  exact affordable hp hu a hj hb hl

theorem sharp (hp : 0 < D) (hu : D ≤ 1/2) {m n : ℕ} (a : Family m n D)
    (b : n ≤ m) (c : n ≠ 0 → D < (1/400:ℝ)^(4^(n-1))) :
    min m ⌊width D - 1⌋₊ ≤ n ∧
    min (m:ℝ) (width D) - 2 < n ∧ (n:ℝ) ≤ min (m:ℝ) (width D) := by
  refine ⟨?_, two hp hu (by positivity) a, le_min (by exact_mod_cast b) (count hp hu c)⟩
  by_cases hw : 0 ≤ width D - 1
  · let j := min m ⌊width D - 1⌋₊
    by_cases hj : 0 < j
    · have h1 : (j:ℝ) ≤ m := by exact_mod_cast (show j ≤ m from min_le_left _ _)
      have h2 : (j:ℝ) ≤ ↑⌊width D-1⌋₊ :=
        Nat.cast_le.mpr (min_le_right m _)
      have h3 := affordable hp hu a hj h1 (by linarith only [h2,Nat.floor_le hw])
      exact Nat.cast_le.mp h3
    · change j ≤ n
      omega
  · rw [Nat.floor_of_nonpos (le_of_not_ge hw)]
    simp

#print axioms pass
#print axioms affordable
#print axioms two
#print axioms sharp
end
end Periodic.PeakCount
