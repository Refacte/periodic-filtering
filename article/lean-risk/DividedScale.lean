import InverseIteration
namespace Periodic.DividedScale
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.InverseIteration
variable {m p : ℕ}

theorem degree (hp : 1 ≤ p) (hm : m = (p+13)/2) :
    7 ≤ m ∧ p+12 ≤ 2*m := by omega

theorem stretch (hm : p+12 ≤ 2*m) : (1/4:ℝ)^m ≤ unit p /4096 := by
  have h : (2:ℝ)^(p+12) ≤ 2^(2*m) := pow_le_pow_right₀ (by norm_num) hm
  rw [pow_add,pow_mul] at h
  rw [unit,div_pow,one_pow]
  field_simp
  norm_num at h ⊢
  exact h

theorem residual (hp : 1 ≤ p) (hm : m = (p+13)/2) {L : ℝ}
    (hl : L ≤ 5/(10*(m:ℝ))) :
    2 * (((1/4:ℝ)^m * 172) * L) < unit p /128 := by
  obtain ⟨h1,h2⟩ := degree hp hm
  have h3 : 7 ≤ (m:ℝ) := by exact_mod_cast h1
  have h4 : L ≤ 1/14 := by
    apply hl.trans
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (1/4:ℝ)^m by positivity)
  linarith only [h5,stretch h2,unit_pos p]

theorem steps {q : ℝ} {s R : ℕ} (hq : 0 ≤ q) (hu : q ≤ unit s) (hr : p+4 ≤ s*R) :
    q^R ≤ unit p/16 := by
  apply (pow_le_pow_left₀ hq hu R).trans
  have h : (2:ℝ)^(p+4) ≤ 2^(s*R) := pow_le_pow_right₀ (by norm_num) hr
  rw [pow_add,pow_mul] at h
  unfold unit
  rw [div_pow,one_pow]
  field_simp
  norm_num at h ⊢
  exact h

#print axioms degree
#print axioms stretch
#print axioms residual
#print axioms steps
end
end Periodic.DividedScale
