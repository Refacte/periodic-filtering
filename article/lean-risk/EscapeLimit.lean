import EscapeOrbit
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Periodic.EscapeLimit
noncomputable section
open Filter Set Real Periodic.EscapeOrbit
open scoped Topology
set_option maxHeartbeats 1000000
variable {z w : ℝ} {k : ℕ}

/-- Lean's iterate k corresponds to y_{k+1} in the article. -/
def scaled (z : ℝ) (k : ℕ) : ℝ := log (yval z k / 2) / 2^k

def err (z : ℝ) (k : ℕ) : ℝ := log (1+(1+z)/(yval z k)^2)

def upper (z : ℝ) (k : ℕ) : ℝ := scaled z k + err z k / 2^k

def G (z : ℝ) : ℝ := ⨆ k : ℕ, scaled z (k+1)

theorem first (z : ℝ) (hk : 0 < k) : (1+z)/2 ≤ yval z k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [yval, f]
  nlinarith [sq_nonneg (yval z n)]

theorem ypos (hz : 0 ≤ z) (hk : 0 < k) : 0 < yval z k :=
  lt_of_lt_of_le (by positivity) (first z hk)

theorem ymono (hz : 0 ≤ z) (hzw : z ≤ w) (k : ℕ) : yval z k ≤ yval w k := by
  induction k with
  | zero => simp [yval]
  | succ k ih =>
    rw [yval, yval, f, f]
    linarith [pow_le_pow_left₀ (positive hz k).1 ih 2]

theorem linear (z : ℝ) (k : ℕ) : k*z/2 ≤ yval z k := by
  induction k with
  | zero => simp [yval]
  | succ k ih =>
    rw [yval, f, Nat.cast_succ]
    nlinarith [sq_nonneg (yval z k - 1)]

theorem hit (hz : 0 < z) : ∃ k, 4 ≤ yval z k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8/z)
  exact ⟨k, le_trans (by linarith [(div_lt_iff₀ hz).mp hk]) (linear z k)⟩

theorem err_nonneg (hz : 0 ≤ z) (k : ℕ) : 0 ≤ err z k := by
  apply log_nonneg
  exact le_add_of_nonneg_right (by positivity)

theorem err_step (hz : 0 ≤ z) (hk : 0 < k) : err z (k+1) ≤ err z k := by
  have hp := ypos hz hk
  apply log_le_log (by positivity)
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [yval]
  exact pow_le_pow_left₀ hp.le (monotone_step hz _) 2

theorem increment (hz : 0 ≤ z) (hk : 0 < k) :
    scaled z (k+1) = scaled z k + err z k / 2^(k+1) := by
  have hp := ypos hz hk
  have ha : yval z (k+1)/2 = (yval z k/2)^2 * (1+(1+z)/(yval z k)^2) := by
    rw [yval, f]
    field_simp
    ring
  unfold scaled err
  rw [ha, log_mul (by positivity) (by positivity), log_pow, pow_succ]
  push_cast
  field_simp
  ring

theorem increasing (hz : 0 ≤ z) : Monotone (fun n : ℕ => scaled z (n+1)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [increment hz (Nat.succ_pos n)]
  exact le_add_of_nonneg_right (div_nonneg (err_nonneg hz _) (by positivity))

theorem decreasing (hz : 0 ≤ z) : Antitone (fun n : ℕ => upper z (n+1)) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold upper
  rw [increment hz (Nat.succ_pos n), pow_succ _ (n+1)]
  have he := err_step hz (Nat.succ_pos n)
  field_simp
  linarith

theorem below (hz : 0 ≤ z) (k : ℕ) : scaled z k ≤ upper z k :=
  le_add_of_nonneg_right (div_nonneg (err_nonneg hz _) (by positivity))

theorem limit (hz : 0 ≤ z) : Tendsto (scaled z) atTop (𝓝 (G z)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_atTop_ciSup (increasing hz)
  refine ⟨upper z 1, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (below hz _).trans (decreasing hz (Nat.zero_le n))

theorem tends (hz : 0 ≤ z) :
    Tendsto (fun k : ℕ => log (yval z k) / (2:ℝ)^k) atTop (𝓝 (G z)) := by
  have he := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop (log 2)
  have hg := (limit hz).add he
  rw [add_zero] at hg
  apply hg.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  unfold scaled
  rw [log_div (ypos hz hn).ne' (by norm_num)]
  ring

theorem bracket (hz : 0 ≤ z) (hk : 0 < k) : scaled z k ≤ G z ∧ G z ≤ upper z k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := (tendsto_add_atTop_iff_nat 1).mpr (limit hz)
  constructor
  · apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop n] with m hm
    exact increasing hz hm
  · apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (below hz _).trans (decreasing hz hm)

theorem bounds (hz : 0 ≤ z) (hk : 0 < k) :
    0 ≤ (2:ℝ)^k * G z - log (yval z k / 2) ∧
    (2:ℝ)^k * G z - log (yval z k / 2) ≤ log (1+(1+z)/(yval z k)^2) := by
  obtain ⟨a,b⟩ := bracket hz hk
  unfold upper at b
  unfold scaled at a b
  rw [← add_div] at b
  have hp : 0 < (2:ℝ)^k := by positivity
  change _ ∧ _ ≤ err z k
  constructor <;> linarith [(div_le_iff₀ hp).mp a, (le_div_iff₀ hp).mp b]

theorem mono : MonotoneOn G (Ici 0) := by
  intro x hx y hy hxy
  apply le_of_tendsto_of_tendsto (tends hx) (tends hy)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_le_div_of_nonneg_right (log_le_log (ypos hx hn) (ymono hx hxy n)) (by positivity)

#print axioms first
#print axioms ypos
#print axioms ymono
#print axioms linear
#print axioms hit
#print axioms err_nonneg
#print axioms err_step
#print axioms increment
#print axioms increasing
#print axioms decreasing
#print axioms below
#print axioms limit
#print axioms tends
#print axioms bracket
#print axioms bounds
#print axioms mono
end
end Periodic.EscapeLimit
