import CapTable

namespace Periodic.CapSlow
open Taper CapTwo CapTable
noncomputable section
set_option maxHeartbeats 1200000

theorem geometric {l c : ℝ} (hc : 0 ≤ c) (hl : l ≤ c/(1+2*c)) :
    left l ≤ (31+17*c)/240 := by
  rw [← tangent_mass]
  apply CapTwo.compare (by unfold profile; fun_prop) (by unfold tangent; fun_prop)
  intro t ht ht'
  rw [show (1:ℝ)-1+t=t by ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  let s := 2-t
  have hs : 0 ≤ s := by unfold s;linarith
  have hs' : s ≤ 2 := by unfold s;linarith
  have z : 0 < 1+2*c := by positivity
  have h : l*(1+2*c) ≤ c := (le_div_iff₀ z).mp hl
  have u : l*(1+c*s) ≤ c := by
    rcases le_total l 0 with h0|h0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)) hc
    · exact le_trans (mul_le_mul_of_nonneg_left
        (show 1+c*s ≤ 1+2*c by nlinarith) h0) h
  have w := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(l*s)))
    (show 0 ≤ 1+c*s by positivity)
  have v : 1 ≤ (1+c*s) * Real.exp (-(l*s)) := by
    linarith [mul_le_mul_of_nonneg_right u hs]
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),one_mul,add_comm 1] at v
  exact v

theorem bracket {l : ℝ} (h : left l = 3/16) : 3/10 < l ∧ l ≤ 14/17 := by
  have a := geometric (c := 3/4) (l := 3/10) (by norm_num) (by norm_num)
  have b : mass (tangent (14/17)) 1 ≤ left (14/17) := by
    apply CapTwo.compare (by unfold tangent;fun_prop) (by unfold profile;fun_prop)
    intro t _ _
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)
  rw [tangent_mass] at b
  exact ⟨increasing.lt_iff_lt.mp (by linarith),increasing.le_iff_le.mp (by linarith)⟩

theorem uniform_failure {a l : ℝ} {k : ℕ} (ha : 0 < a) (hl : l ≤ 1/4) (hk : 40 ≤ k) :
    heights a l k (4*k+2) < 3/32 * samples a l k (4*k+2) := by
  have h := geometric (c := 1/2) (l := l) (by norm_num) (by linarith)
  apply CapTwo.fails ha (by omega)
  have hp : 40 ≤ (k:ℝ) := by exact_mod_cast hk
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k)]

#print axioms geometric
#print axioms bracket
#print axioms uniform_failure
end
end Periodic.CapSlow
