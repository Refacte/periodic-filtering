import EscapeExp
namespace Periodic.EscapeCut
noncomputable section
open Real Periodic.EscapeExp Periodic.EscapeLimit Periodic.EscapeDecision
set_option maxHeartbeats 1000000
variable {a W : ℝ} {D P s k : ℕ}

def threshold (a : ℝ) (D P : ℕ) := ⌈2 * result a D * 2^P⌉₊

theorem mesh_small (hD : 7 ≤ D) : mesh D ≤ 1/128 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hD
  norm_num at h
  exact one_div_le_one_div_of_le (by norm_num) h

theorem ample (ha : (D:ℝ) ≤ a) : 1 ≤ mesh D * exp a := by
  have he : (2:ℝ)^D ≤ exp a := by
    calc
      _ ≤ (exp 1)^D := pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) D
      _ = exp (D:ℝ) := by rw [← exp_nat_mul, mul_one]
      _ ≤ _ := exp_le_exp.mpr ha
  unfold mesh
  rw [one_div, inv_mul_eq_div, one_le_div (by positivity : (0:ℝ) < 2^D)]
  exact he

theorem num_pos (ha : 0 ≤ a) (D : ℕ) : 0 < numerator a D := by
  have h := (exp_pos a).trans_le (enclosure ha D).1
  unfold result at h
  rw [lt_div_iff₀ (by positivity : (0:ℝ) < 2^D), zero_mul] at h
  exact_mod_cast h

theorem aligned (ha : 0 ≤ a) (hp : D ≤ P) :
    (threshold a D P:ℝ)/2^P = 2*result a D := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  have e : 2*result a D*2^(D+r) = ((2*(numerator a D).toNat*2^r : ℕ) : ℝ) := by
    have he : ((numerator a D).toNat:ℝ) = (numerator a D:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (num_pos ha D).le
    unfold result
    push_cast
    rw [he, pow_add]
    field_simp
  rw [div_eq_iff (by positivity : (2:ℝ)^(D+r) ≠ 0)]
  unfold threshold
  rw [e, Nat.ceil_natCast]

theorem guard (ha : 0 ≤ a) (hp : D ≤ P) :
    2*exp a ≤ (threshold a D P:ℝ)/2^P ∧
    (threshold a D P:ℝ)/2^P ≤ 2*(1+8*mesh D)*exp a := by
  rw [aligned ha hp]
  obtain ⟨l,u⟩ := enclosure ha D
  constructor <;> linarith

/-- Run the full integer trial with its threshold constructed by the outward
exponential routine. No numerical enclosure hypotheses are left. -/
theorem verdict (hD : 7 ≤ D) (hp : D ≤ P) (hk : 0 < k) (hs : 0 < s) (τ : ℕ)
    (hW : 0 < W) (ht : (2:ℝ)^s*G W = a) (ha : (D:ℝ) ≤ a) (V : ℕ) :
    if test V (2^P) k τ (threshold a D P) s then W ≤ (V:ℝ)/2^P
    else (V:ℝ)/2^P-6*mesh P ≤ (1+128*mesh D)*W := by
  have hd : (7:ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨hu,hu'⟩ := guard (by linarith : 0 ≤ a) hp
  have he := decision (M := 2^P) (C := threshold a D P) (by positivity) hk hs τ hW ht
    (by linarith) (mesh_bounds D).1.le (mesh_small hD) (ample ha)
    (by push_cast; exact hu) (by push_cast; exact hu') V
  push_cast at he
  exact he

#print axioms mesh_small
#print axioms ample
#print axioms num_pos
#print axioms aligned
#print axioms guard
#print axioms verdict
end
end Periodic.EscapeCut
