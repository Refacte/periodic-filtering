import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
namespace Periodic.PhaseFourier
noncomputable section
set_option maxHeartbeats 1200000

/-- Majorant starting at Nyquist, for the function and derivatives through order two. -/
def env (n : ℕ) : ℝ := (7 * ((n:ℝ) + 64))^3 / 22^(64+n)

theorem halves (n : ℕ) : env (n+1) ≤ env n * (1/2) := by
  have h : (7 * ((n:ℝ) + 1 + 64))^3 ≤ (2*(7*((n:ℝ)+64)))^3 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [(Nat.cast_nonneg (α := ℝ) n)]
  unfold env
  rw [Nat.cast_add, Nat.cast_one, ← Nat.add_assoc, pow_succ (22:ℝ) (64+n)]
  field_simp
  linarith only [h, show 0 ≤ (7 * ((n:ℝ) + 64))^3 by positivity]

theorem geometric (n : ℕ) : env n ≤ env 0 * (1/2)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    exact (halves n).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem majorant : Summable env ∧ ∑' n, env n ≤ env 0 * 2 := by
  have h := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_left (env 0)
  have a := Summable.of_nonneg_of_le (g := env) (by intro n; unfold env; positivity) geometric h.summable
  refine ⟨a, (a.tsum_le_tsum geometric h.summable).trans ?_⟩
  rw [h.tsum_eq]
  norm_num

/-- Two signs and a possible folded copy, under the pointwise envelope hypothesis. -/
theorem folded {M : ℝ} (hM : 0 ≤ M) (a : ℕ → ℝ)
    (ha : ∀ i, |a i| ≤ 4*M*env i) :
    Summable (fun i => |a i|) ∧ ∑' i, |a i| ≤ 4*M*(env 0*2) := by
  have h := majorant.1.hasSum.mul_left (4*M)
  have t := Summable.of_nonneg_of_le (fun i => abs_nonneg (a i)) ha h.summable
  refine ⟨t, (t.tsum_le_tsum ha h.summable).trans ?_⟩
  rw [h.tsum_eq]
  exact mul_le_mul_of_nonneg_left majorant.2 (by positivity)

theorem second (a : ℕ → ℝ) (ha : ∀ i, |a i| ≤ 4*10^18*env i) :
    ∑' i, |a i| < 1 / 10^55 := by
  apply lt_of_le_of_lt (folded (by positivity : (0:ℝ) ≤ 10^18) a ha).2
  norm_num [env]

theorem third (a : ℕ → ℝ) (ha : ∀ i, |a i| ≤ 4*10^28*env i) :
    ∑' i, |a i| < 1 / 10^48 := by
  apply lt_of_le_of_lt (folded (by positivity : (0:ℝ) ≤ 10^28) a ha).2
  norm_num [env]

#print axioms halves
#print axioms geometric
#print axioms majorant
#print axioms folded
#print axioms second
#print axioms third
end
end Periodic.PhaseFourier
