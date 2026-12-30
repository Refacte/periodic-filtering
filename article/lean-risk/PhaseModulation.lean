import PhasePaths
import PhaseRational
import PhaseLogRatio
namespace Periodic.PhaseModulation
noncomputable section
open Real Filter Set Periodic.PhaseProfile Periodic.PhaseDisplacement
open Periodic.PhaseTarget
open scoped Topology
set_option maxHeartbeats 1400000

def wave (t : ℝ) := Φ t + log t/log 2

def remainder (T : ℝ) := 2*π/√(W T) - log (1/T)/log 2

theorem identity {t : ℝ} (ht : 1 ≤ t) (hu : t < 2) (n : ℕ) :
    remainder (t/2^n) = offset (t/2^n) + log t/log 2 := by
  have hp : 0 < t := by linarith
  have hl : log 2 ≠ 0 := (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [remainder,offset,(exact_scale ht hu n).1,one_div,log_inv,
    log_div hp.ne' (by positivity),log_pow]
  field_simp
  ring

theorem fixed {t : ℝ} (ht : 1 ≤ t) (hu : t < 2) :
    Tendsto (remainder ∘ fun n : ℕ => t/2^n) atTop (𝓝 (wave t)) := by
  apply ((PhasePaths.fixed ht hu).add_const (log t/log 2)).congr'
  exact Eventually.of_forall (fun n => (identity ht hu n).symm)

theorem unique {c : ℝ} (h : Tendsto remainder (𝓝[>] (0:ℝ)) (𝓝 c))
    {t : ℝ} (ht : 1 ≤ t) (hu : t < 2) : wave t = c :=
  tendsto_nhds_unique (fixed ht hu) (h.comp (PhasePaths.targets (fun _ => ⟨ht,hu⟩)))

theorem obstruction (h : 0 < Φ (3/2) - Φ 1 + log (3/2)/log 2) :
    ¬ ∃ c, Tendsto remainder (𝓝[>] (0:ℝ)) (𝓝 c) := by
  rintro ⟨c,hc⟩
  have a := unique hc (t := 1) le_rfl (by norm_num)
  have b := unique hc (t := 3/2) (by norm_num) (by norm_num)
  rw [wave,log_one,zero_div,add_zero] at a
  rw [wave] at b
  linarith

/-- Two finite rational identities, kept separate from the analytic argument. -/
def Rows : Prop := PhaseRational.center 1 64 = 295714966409736486887/2^67 ∧
  PhaseRational.center (3/2) 64 = 418779488078112825165/2^68

theorem six (h : Rows) :
    (2003842556361964177/10^18 < Φ 1 ∧ Φ 1 < 2003842556361964178/10^18) ∧
    (4050499615/10^17 < Φ (3/2)-Φ 1+log (3/2)/log 2 ∧
      Φ (3/2)-Φ 1+log (3/2)/log 2 < 4050499616/10^17) := by
  have ha := PhaseRational.enclosure (t := 1) (d := 64) le_rfl (by norm_num) (by decide)
  have hb := PhaseRational.enclosure (t := 3/2) (d := 64) (by norm_num) (by norm_num) (by decide)
  rw [h.1] at ha
  rw [h.2] at hb
  push_cast at ha hb
  unfold Φ
  obtain ⟨a,b⟩ := ha
  obtain ⟨c,d⟩ := hb
  obtain ⟨e,f⟩ := PhaseLogRatio.ratio
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem conclusion (h : Rows) :
    ¬ ∃ c, Tendsto remainder (𝓝[>] (0:ℝ)) (𝓝 c) :=
  obstruction (lt_trans (by norm_num) (six h).2.1)

#print axioms identity
#print axioms fixed
#print axioms unique
#print axioms obstruction
#print axioms six
#print axioms conclusion
end
end Periodic.PhaseModulation
