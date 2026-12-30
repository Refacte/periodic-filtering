import PhaseDisplacement
namespace Periodic.PhasePaths
noncomputable section
open Real Filter Set Periodic.PhaseTarget Periodic.PhaseProfile Periodic.PhaseDisplacement
open scoped Topology
set_option maxHeartbeats 1200000
variable {t : ℝ} {s : ℕ → ℝ}

theorem targets (hs : ∀ n, 1 ≤ s n ∧ s n < 2) :
    Tendsto (fun n => s n / 2^n) atTop (𝓝[>] (0:ℝ)) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)).const_div_atTop 2
  have hp : ∀ n, 0 < s n / 2^n :=
    fun n => div_pos (by linarith [(hs n).1]) (by positivity)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun n => (hp n).le) ?_,Eventually.of_forall hp⟩
  exact fun n => div_le_div_of_nonneg_right (hs n).2.le (by positivity)

theorem normalized (ht : t ∈ Icc (1:ℝ) 2) (hs : ∀ n, 1 ≤ s n ∧ s n < 2)
    (hc : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => offset (s n / 2^n)) atTop (𝓝 (Φ t)) := by
  have h' : Tendsto s atTop (𝓝[Icc 1 2] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc,Eventually.of_forall (fun n => ⟨(hs n).1,(hs n).2.le⟩)⟩
  have hh := ((PhaseProfile.continuity t ht).tendsto.comp h').add (small.comp (targets hs))
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards with n
  change Φ (s n) + PhaseDisplacement.residual (s n / 2^n) = _
  rw [PhaseDisplacement.residual,(exact_scale (hs n).1 (hs n).2 n).2]
  ring

theorem fixed (ht : 1 ≤ t) (hu : t < 2) :
    Tendsto (fun n : ℕ => offset (t/2^n)) atTop (𝓝 (Φ t)) :=
  normalized ⟨ht,hu.le⟩ (fun _ => ⟨ht,hu⟩) tendsto_const_nhds

def approach (t : ℝ) (n : ℕ) := t-(t-1)/(n+1)

theorem inside (ht : t ∈ Icc (1:ℝ) 2) (n : ℕ) :
    1 ≤ approach t n ∧ approach t n < 2 := by
  unfold approach
  constructor
  · rw [le_sub_comm,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.1) (Nat.cast_nonneg (α := ℝ) n)]
  · rcases ht.1.eq_or_lt with h|h
    · rw [← h]; norm_num
    · exact (sub_lt_self _ (div_pos (sub_pos.mpr h) (by positivity))).trans_le ht.2

theorem approach_limit (t : ℝ) : Tendsto (approach t) atTop (𝓝 t) := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  have ha := (tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (g := fun n : ℕ => (n:ℝ)+1) (fun n => by linarith) h).const_div_atTop (t-1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub ha

theorem realize (ht : t ∈ Icc (1:ℝ) 2) :
    ∃ T : ℕ → ℝ, Tendsto T atTop (𝓝[>] (0:ℝ)) ∧ Tendsto (offset ∘ T) atTop (𝓝 (Φ t)) :=
  ⟨_,targets (inside ht),normalized ht (inside ht) (approach_limit t)⟩

#print axioms targets
#print axioms normalized
#print axioms fixed
#print axioms inside
#print axioms approach_limit
#print axioms realize
end
end Periodic.PhasePaths
