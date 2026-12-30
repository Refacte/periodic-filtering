import CriticalChains
namespace Periodic.CriticalRate
noncomputable section
open Real Set Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {v r : ℝ}

def f (v y : ℝ) := (1+v+y^2)/2

def y (v r : ℝ) (j : ℕ) := (f v)^[j] (1+r)

def scaled (v r : ℝ) (j : ℕ) := log (y v r j / 2) / 2^j

def upper (v r : ℝ) (j : ℕ) := log ((y v r j + 1) / 2) / 2^j

def g (v r : ℝ) := ⨆ j : ℕ, scaled v r j

theorem init (v r : ℝ) : y v r 0 = 1+r := rfl

theorem succ (v r : ℝ) (j : ℕ) : y v r (j+1) = f v (y v r j) :=
  Function.iterate_succ_apply' _ _ _

theorem shift (v r : ℝ) (j : ℕ) :
    y v r j = 1 + (fun x : ℝ => x + (x^2+v)/2)^[j] r := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [succ, ih, Function.iterate_succ_apply', f]
    ring

theorem floor (hv : 0 ≤ v) (hr : 4/5 ≤ r) (j : ℕ) : 9/5 ≤ y v r j := by
  induction j with
  | zero => rw [init]; linarith
  | succ j ih =>
    rw [succ, f]
    nlinarith [sq_nonneg (y v r j - 1)]

theorem increasing (hv : 0 ≤ v) (hr : 4/5 ≤ r) : Monotone (scaled v r) := by
  apply monotone_nat_of_le_succ
  intro j
  have hp : 0 < y v r j := by linarith [floor hv hr j]
  have h : (y v r j/2)^2 ≤ y v r (j+1)/2 := by rw [succ, f]; linarith
  have hl := log_le_log (by positivity) h
  rw [log_pow] at hl
  push_cast at hl
  unfold scaled
  rw [pow_succ]
  field_simp
  linarith

/-- A unit-wide upper bracket holds whenever 2+v ≤ 2y. -/
theorem decreasing (hv : 0 ≤ v) (hv' : v ≤ 1/10) (hr : 4/5 ≤ r) :
    Antitone (upper v r) := by
  apply antitone_nat_of_succ_le
  intro j
  have hp := floor hv hr j
  have hq : 0 < y v r (j+1) := by linarith [floor hv hr (j+1)]
  have h : (y v r (j+1)+1)/2 ≤ ((y v r j+1)/2)^2 := by rw [succ, f]; linarith
  have hl := log_le_log (by positivity) h
  rw [log_pow] at hl
  push_cast at hl
  unfold upper
  rw [pow_succ]
  field_simp
  linarith

theorem below (hv : 0 ≤ v) (hr : 4/5 ≤ r) (j : ℕ) : scaled v r j ≤ upper v r j :=
  div_le_div_of_nonneg_right (log_le_log (by linarith [floor hv hr j]) (by linarith))
    (by positivity)

theorem limit (hv : 0 ≤ v) (hv' : v ≤ 1/10) (hr : 4/5 ≤ r) :
    Tendsto (scaled v r) atTop (𝓝 (g v r)) := by
  apply tendsto_atTop_ciSup (increasing hv hr)
  refine ⟨upper v r 0, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (below hv hr _).trans (decreasing hv hv' hr (Nat.zero_le n))

theorem tends (hv : 0 ≤ v) (hv' : v ≤ 1/10) (hr : 4/5 ≤ r) :
    Tendsto (fun j : ℕ => log (1+(fun x : ℝ => x+(x^2+v)/2)^[j] r)/(2:ℝ)^j) atTop
      (𝓝 (g v r)) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).const_div_atTop (log 2)
  have ht := (limit hv hv' hr).add h
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with j
  unfold scaled
  rw [← shift, log_div (by linarith [floor hv hr j]) (by norm_num)]
  ring

theorem bracket (hv : 0 ≤ v) (hv' : v ≤ 1/10) (hr : 4/5 ≤ r) (j : ℕ) :
    scaled v r j ≤ g v r ∧ g v r ≤ upper v r j := by
  have h := limit hv hv' hr
  constructor
  · apply ge_of_tendsto h
    filter_upwards [eventually_ge_atTop j] with n hn
    exact increasing hv hr hn
  · apply le_of_tendsto h
    filter_upwards [eventually_ge_atTop j] with n hn
    exact (below hv hr _).trans (decreasing hv hv' hr hn)

theorem bounds (hv : 0 ≤ v) (hv' : v ≤ 1/10) (hr : 4/5 ≤ r) (j : ℕ) :
    y v r j ≤ 2*exp (2^j*g v r) ∧ 2*exp (2^j*g v r) ≤ y v r j + 1 := by
  obtain ⟨a,b⟩ := bracket hv hv' hr j
  have h : 0 < y v r j := by linarith [floor hv hr j]
  have hp : (0:ℝ) < 2^j := by positivity
  unfold scaled at a
  unfold upper at b
  rw [div_le_iff₀ hp, mul_comm (g v r)] at a
  rw [le_div_iff₀ hp, mul_comm (g v r)] at b
  have hl := exp_le_exp.mpr a
  have hu := exp_le_exp.mpr b
  rw [exp_log (by positivity)] at hl hu
  constructor <;> linarith

#print axioms init
#print axioms succ
#print axioms shift
#print axioms floor
#print axioms increasing
#print axioms decreasing
#print axioms below
#print axioms limit
#print axioms tends
#print axioms bracket
#print axioms bounds
end
end Periodic.CriticalRate
