import EscapeCertificate
namespace Periodic.PhaseTarget
noncomputable section
open Real Filter Set Periodic.EscapeLimit
open scoped Topology
set_option maxHeartbeats 1200000
variable {T t : ℝ} {j : ℕ}

def W (T : ℝ) := if h : 0 ≤ T then (EscapeCertificate.inverse_unique h).exists.choose else 0

theorem inverse (h : 0 ≤ T) : 0 ≤ W T ∧ G (W T) = T := by
  rw [W,dif_pos h]
  exact (EscapeCertificate.inverse_unique h).exists.choose_spec

theorem exists_scale (h : 0 < T) : ∃ j : ℕ, 1 ≤ T*2^j := by
  obtain ⟨j,hj⟩ := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).eventually
    (eventually_ge_atTop (1/T)) |>.exists
  exact ⟨j,by rw [mul_comm]; exact (div_le_iff₀ h).mp hj⟩

def J (T : ℝ) := if h : 0 < T then Nat.find (exists_scale h) else 0

def mant (T : ℝ) := T*2^(J T)

theorem lower (h : 0 < T) : 1 ≤ mant T := by
  rw [mant,J,dif_pos h]
  exact Nat.find_spec (exists_scale h)

theorem minimal (h : 0 < T) (hj : 1 ≤ T*2^j) : J T ≤ j := by
  rw [J,dif_pos h]
  exact Nat.find_min' (exists_scale h) hj

theorem upper (h : 0 < T) (hu : T < 2) : mant T < 2 := by
  unfold mant
  cases he : J T with
  | zero => simpa using hu
  | succ n =>
    have hc : T*2^n < 1 := by
      by_contra! hh
      have hh' := minimal h hh
      omega
    rw [pow_succ,← mul_assoc]
    linarith

theorem exact_scale (ht : 1 ≤ t) (hu : t < 2) (j : ℕ) :
    J (t/2^j) = j ∧ mant (t/2^j) = t := by
  have hp : 0 < t := by linarith
  have h : 0 < t/2^j := by positivity
  have he : t/2^j*2^j=t := div_mul_cancel₀ _ (by positivity)
  have hl := minimal h (show 1 ≤ t/2^j*2^j by rw [he]; exact ht)
  have hr : j ≤ J (t/2^j) := by
    by_contra! hc
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
        (show J (t/2^j) + 1 ≤ j by omega)) h.le
    rw [pow_succ,← mul_assoc,he] at hh
    have hm := lower h
    unfold mant at hm
    linarith
  exact ⟨le_antisymm hl hr,by rw [mant,le_antisymm hl hr,he]⟩

theorem reconstruct (T : ℝ) : mant T/2^(J T) = T := by
  rw [mant,mul_div_cancel_right₀ _ (by positivity)]

theorem large : Tendsto J (𝓝[>] (0:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2^n by positivity))] with T hT h
  change T < 1/2^n at h
  by_contra! hc
  have hh := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc.le) (show 0 < T from hT).le
  exact not_lt_of_ge ((lower hT).trans hh) ((lt_div_iff₀ (by positivity)).mp h)

#print axioms inverse
#print axioms exists_scale
#print axioms lower
#print axioms minimal
#print axioms upper
#print axioms exact_scale
#print axioms reconstruct
#print axioms large
end
end Periodic.PhaseTarget
