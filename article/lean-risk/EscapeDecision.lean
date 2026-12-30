import EscapeTrial
import EscapeBisection
namespace Periodic.EscapeDecision
noncomputable section
open Real Periodic.EscapeOrbit Periodic.EscapeLimit Periodic.EscapeTrial
set_option maxHeartbeats 1000000
variable {M V s k C : ℕ} {a d v W U : ℝ}

/-- Test including the immediate low assignment. -/
def test (V M k τ C s : ℕ) : Bool :=
  if V ≤ 6 then false else run V M k τ C (-(M:ℤ)) s

theorem high (hs : 0 < s) (hv : 0 ≤ v) (hW : 0 < W)
    (ht : (2:ℝ)^s*G W = a) (hu : 2*exp a ≤ U) (hy : U ≤ yval v s) : W ≤ v := by
  have hl := log_le_log (exp_pos a) (show exp a ≤ yval v s/2 by linarith)
  rw [log_exp] at hl
  by_contra! hlt
  have hG := EscapeCertificate.strict hv hW.le hlt
  linarith [mul_lt_mul_of_pos_left hG (by positivity : (0:ℝ) < 2^s), (bounds hv hs).1]

theorem low (hs : 0 < s) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (he : 1 ≤ d*exp a) (hu : U ≤ 2*(1+8*d)*exp a) (hy : yval v s < U) :
    (2:ℝ)^s*G v ≤ a+12*d := by
  have h := EscapeBisection.height hv hs
  have hp := ypos hv hs
  have hl : yval v s/2+1 ≤ (1+9*d)*exp a := by linarith
  have hf := h.trans (log_le_log (by positivity) hl)
  rw [log_mul (by positivity) (by positivity), log_exp] at hf
  linarith [log_le_sub_one_of_pos (show 0 < 1+9*d by positivity)]

theorem decision (hM : 0 < M) (hk : 0 < k) (hs : 0 < s) (τ : ℕ)
    (hW : 0 < W) (ht : (2:ℝ)^s*G W = a) (ha : 1 ≤ a)
    (hd : 0 ≤ d) (hd' : d ≤ 1/128) (he : 1 ≤ d*exp a)
    (hu : 2*exp a ≤ (C:ℝ)/M) (hu' : (C:ℝ)/M ≤ 2*(1+8*d)*exp a) (V : ℕ) :
    if test V M k τ C s then W ≤ (V:ℝ)/M
    else (V:ℝ)/M-6*(1/M) ≤ (1+128*d)*W := by
  have hh : 6*(1/(M:ℝ)) = 6/M := by ring
  by_cases htiny : V ≤ 6
  · rw [test, if_pos htiny, if_neg (by decide : ¬ (false = true)), hh]
    have h : (V:ℝ)/M ≤ 6/M :=
      div_le_div_of_nonneg_right (by exact_mod_cast htiny) (by positivity)
    exact (sub_nonpos.mpr h).trans (by positivity)
  have hV := lt_of_not_ge htiny
  have hv : 0 ≤ (V:ℝ)/M-6*(1/M) := by
    rw [hh]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hV.le) (by positivity))
  have hg := decide_start hM hV hk τ C s
  rw [test, if_neg htiny]
  split at hg <;> rename_i htest
  · rw [if_pos htest]
    exact high hs (by positivity) hW ht hu hg
  · rw [if_neg htest]
    have hl := low hs hv hd he hu' hg
    exact (EscapeCertificate.upper (one_le_pow₀ (by norm_num)) ha hW ht hd hd' hl).trans
      (by nlinarith)

#print axioms high
#print axioms low
#print axioms decision
end
end Periodic.EscapeDecision
