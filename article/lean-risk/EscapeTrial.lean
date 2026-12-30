import EscapeMachine
namespace Periodic.EscapeTrial
noncomputable section
open Periodic.EscapeOrbit Periodic.EscapeMachine
set_option maxHeartbeats 1000000
variable {M V s k i : ℕ} {X : ℤ}

/-- Integer comparison, including the final time. The threshold τ may choose
either the accelerated algorithm or one of the alternatives using more single steps. -/
def run (V M k τ C : ℕ) (X : ℤ) (s : ℕ) : Bool :=
  if (C:ℤ) ≤ X+M then true
  else if _hs : 0 < s then
    run V M k τ C (move X V M s k τ) (s - stride X V M s k τ)
  else false
termination_by s
decreasing_by exact Nat.sub_lt _hs (distance X V M k τ _hs).1

theorem threshold (X : ℤ) (C : ℕ) (hM : 0 < M) :
    (C:ℤ) ≤ X+M ↔ (C:ℝ)/M ≤ height X M := by
  unfold height
  rw [← div_self (show (M:ℝ) ≠ 0 by positivity), ← add_div,
    div_le_div_iff_of_pos_right (by positivity : (0:ℝ) < M)]
  norm_cast

theorem rising (V M : ℕ) : Monotone (yval ((V:ℝ)/M)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [yval]
  exact monotone_step (by positivity) _

theorem decide_from (hM : 0 < M) (hV : 6 ≤ V) (hk : 0 < k) (τ C : ℕ)
    (ha : yval ((V:ℝ)/M-6*(1/M)) i ≤ height X M)
    (hb : height X M ≤ yval ((V:ℝ)/M) i) (s : ℕ) :
    if run V M k τ C X s then (C:ℝ)/M ≤ yval ((V:ℝ)/M) (i+s)
    else yval ((V:ℝ)/M-6*(1/M)) (i+s) < (C:ℝ)/M := by
  induction s using Nat.strong_induction_on generalizing X i with
  | h s ih =>
    rw [run]
    by_cases hit : (C:ℤ) ≤ X+M
    · rw [if_pos hit, if_pos rfl]
      exact (((threshold X C hM).mp hit).trans hb).trans (rising V M (Nat.le_add_right _ _))
    rw [if_neg hit]
    by_cases hs : 0 < s
    · rw [dif_pos hs]
      have hd := distance X V M k τ hs
      obtain ⟨a,b⟩ := invariant hM hV hk hs τ ha hb
      have q := ih _ (Nat.sub_lt hs hd.1) a b
      rw [Nat.add_assoc, Nat.add_sub_of_le hd.2] at q
      exact q
    · rw [dif_neg hs, if_neg (by decide : ¬ (false = true))]
      rw [Nat.eq_zero_of_not_pos hs, Nat.add_zero]
      exact lt_of_le_of_lt ha (lt_of_not_ge fun h => hit ((threshold X C hM).mpr h))

/-- Full orbit branch for V above the immediate low cutoff. A positive comparison
threshold makes the extra initial test vacuous. -/
theorem decide_start (hM : 0 < M) (hV : 6 < V) (hk : 0 < k) (τ C s : ℕ) :
    if run V M k τ C (-(M:ℤ)) s then (C:ℝ)/M ≤ yval ((V:ℝ)/M) s
    else yval ((V:ℝ)/M-6*(1/M)) s < (C:ℝ)/M := by
  have hz : height (-(M:ℤ)) M = 0 := by
    unfold height
    push_cast
    field_simp
    ring
  simpa only [Nat.zero_add] using
    (decide_from (X := -(M:ℤ)) (i := 0) hM hV.le hk τ C
      (by rw [hz, yval]) (by rw [hz, yval]) s)

#print axioms threshold
#print axioms rising
#print axioms decide_from
#print axioms decide_start
end
end Periodic.EscapeTrial
