import PeakBase
namespace Periodic.PeakCycle
noncomputable section
open PeakBase RateTransfer
set_option maxHeartbeats 2400000

/-- k=n+1 desired lags. At i=0 to i=n index the quantities X_{2i}
and d_{2i}; the final zero-drop depth is d (n+1). -/
structure Pass (n : ℕ) (X d : ℕ → ℝ) : Prop where
  initial : X 0 ≤ fac n * b n
  gain : ∀ i < n, X i ≤ 2.2/64*b (n-(i+1))^4 →
    X (i+1) ≤ fac (n-(i+1))*b (n-(i+1)) ∧ b (n-(i+1))^4/128 < d (i+1)
  final : 0.0003 ≤ X n + d (n+1)

variable {n i : ℕ} {X d : ℕ → ℝ}

theorem advance (s : Pass n X d) (hi : i < n) (hx : X i ≤ fac (n-i)*b (n-i)) :
    X (i+1) ≤ fac (n-(i+1))*b (n-(i+1)) ∧ b (n-(i+1))^4/128 < d (i+1) := by
  apply s.gain i hi
  rw [show n-i=n-(i+1)+1 by omega,fac,scale] at hx
  linarith only [hx]

theorem all (s : Pass n X d) (hi : i ≤ n) : X i ≤ fac (n-i)*b (n-i) := by
  induction i with
  | zero => exact s.initial
  | succ i ih => exact (advance s hi (ih (by omega))).1

theorem active (s : Pass n X d) {D : ℝ} (hw : D ≤ dy (-(4^(n+2)))) (hi : i ≤ n) :
    D < d (i+1) := by
  rcases hi.eq_or_lt with h|h
  · subst i
    have q := all s (le_refl n)
    rw [Nat.sub_self,fac] at q
    exact (hw.trans_lt (terminal n)).trans_le (by linarith only [q,s.final])
  · have g := (advance s h (all s h.le)).2
    exact (hw.trans_lt (price (m:=n-(i+1)) (by omega))).trans g

#print axioms advance
#print axioms all
#print axioms active
end
end Periodic.PeakCycle
