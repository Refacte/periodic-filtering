import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Filter114.Tail

-- One radius change per site. A margin of 50 powers applies to both charts.
theorem slack (x : ℝ) (hx : 0 ≤ x) (hsmall : x ≤ 1/2450)
    (K p : ℕ) (h : K+50 ≤ p) :
    (1+40*x)*(1+x)^K ≤ (1-8*x)*(1+x)^p := by
  have h1 : 1 + 50*x ≤ (1+x)^50 := by
    have t := one_add_mul_le_pow (show (-2:ℝ) ≤ x by linarith) 50
    norm_num at t
    linarith
  have h2 : 1 + 40*x ≤ (1-8*x)*(1+50*x) := by
    nlinarith [mul_nonneg hx (show 0 ≤ 2-400*x by linarith)]
  have h3 : 0 ≤ 1-8*x := by linarith
  calc
    _ ≤ (1-8*x)*(1+50*x)*(1+x)^K := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (1-8*x)*((1+x)^K*(1+50*x)) := by ring
    _ ≤ (1-8*x)*((1+x)^K*(1+x)^50) := by gcongr
    _ ≤ (1-8*x)*(1+x)^p := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) h) h3

-- After division by the radius, an arbitrary terminal discrepancy shrinks.
theorem backward (E : ℕ → ℝ) (a b : ℕ) (h : a ≤ b)
    (step : ∀ j, a ≤ j → j < b → ((j:ℝ)+1)*E j ≤ j*E (j+1)) :
    (b:ℝ)*E a ≤ (a:ℝ)*E b := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    have e := ih (fun i hi hlt => step i hi (by omega))
    have d := step j hj (by omega)
    by_cases hz : j=0
    · have ha : a = 0 := by omega
      subst a
      subst j
      norm_num at d ⊢
      exact d
    have hp : (0:ℝ)<j := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [Nat.cast_succ]
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ (j:ℝ)+1 by positivity),
      mul_le_mul_of_nonneg_left d (Nat.cast_nonneg (α := ℝ) a)]

theorem erasure (E : ℕ → ℝ) (a : ℕ)
    (step : ∀ j ≥ a, ((j:ℝ)+1)*E j ≤ j*E (j+1))
    (bounded : ∀ j ≥ a, E j ≤ 2) (pos : 0 ≤ E a) : E a = 0 := by
  by_contra hn
  have hp := pos.lt_of_ne (Ne.symm hn)
  obtain ⟨m,hm⟩ := exists_nat_gt ((a:ℝ)*2 / E a)
  have ht : (a:ℝ)*2 < ((m+a:ℕ):ℝ)*E a := by
    apply (div_lt_iff₀ hp).mp
    exact lt_of_lt_of_le hm (by exact_mod_cast Nat.le_add_right m a)
  have hh : a ≤ m+a := by omega
  exact (not_le_of_gt ht) ((backward E a (m+a) hh (fun j hj _ => step j hj)).trans
    (mul_le_mul_of_nonneg_left (bounded _ hh) (by positivity)))

#print axioms slack
#print axioms backward
#print axioms erasure
end Filter114.Tail
