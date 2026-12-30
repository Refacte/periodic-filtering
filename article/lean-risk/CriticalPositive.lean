import CriticalStart
namespace Periodic.CriticalPositive
noncomputable section
open Real Periodic.EscapeExp Periodic.CriticalRate Periodic.CriticalStart
open Periodic.CriticalReverse Periodic.CriticalGridSize Periodic.CriticalChains
set_option maxHeartbeats 1000000
variable {P M d : ℕ} {t r : ℝ}

/-- Integer b returned by reversing the rounded high orbit, then subtracting H. -/
def units (t : ℝ) (P M : ℕ) : ℤ :=
  (steps (2^P) (seed t P) (k P+2+M) : ℤ) - 2^P

theorem shift (t : ℝ) (P M : ℕ) :
    1+(units t P M:ℝ)/2^P = (steps (2^P) (seed t P) (k P+2+M):ℝ)/2^P := by
  unfold units
  push_cast
  field_simp
  ring

theorem exponential (ht : 1 ≤ t) (hr : 4/5 ≤ r) (hg : g 0 r = t/4)
    (hp : 7 ≤ P) (hm : k P+12 ≤ M) :
    1+b r M ≤ 1+(units t P M:ℝ)/2^P ∧
    1+(units t P M:ℝ)/2^P ≤ exp (2*M*mesh P)*(1+b r M) := by
  obtain ⟨hl,hu⟩ := start ht hr hg hp
  have hw : 1 ≤ y 0 r (k P+2) := by linarith [CriticalRate.floor le_rfl hr (k P+2)]
  have hd := (mesh_bounds P).1
  obtain ⟨_,a,c⟩ := chain (H := 2^P) (Y := seed t P) (e := 10*mesh P) hw
    (by positivity) (by positivity) (by push_cast; exact hl) (by push_cast; exact hu) (k P+2+M)
  rw [recover hr] at a c
  push_cast at a c
  rw [shift]
  refine ⟨a, c.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) ?_)⟩
  · have hx : (k P:ℝ)+12 ≤ M := by exact_mod_cast hm
    unfold mesh
    unfold mesh at hd
    linarith only [mul_le_mul_of_nonneg_right hx hd.le]
  · linarith [(reverse_step (by linarith : 0 < r) M).1]

theorem logarithmic (ht : 1 ≤ t) (hr : 4/5 ≤ r) (hg : g 0 r = t/4)
    (hp : 7 ≤ P) (hm : k P+12 ≤ M) :
    0 ≤ log (1+(units t P M:ℝ)/2^P) - log (1+b r M) ∧
    log (1+(units t P M:ℝ)/2^P) - log (1+b r M) ≤ 2*M*mesh P := by
  obtain ⟨a,c⟩ := exponential ht hr hg hp hm
  have hb : 0 < 1+b r M := by linarith [(reverse_step (by linarith : 0 < r) M).1]
  have h := log_le_log (hb.trans_le a) c
  rw [log_mul (by positivity) hb.ne', log_exp] at h
  exact ⟨sub_nonneg.mpr (log_le_log hb a), sub_le_iff_le_add.mpr h⟩

/-- Absolute error at the production choices of the order, block and grid. -/
theorem endpoint (ht : 1 ≤ t) (hr : 4/5 ≤ r) (hu : r ≤ 4) (hg : g 0 r = t/4)
    (hM : M = 32*((d+9)/2)) (hP : P = d+6*M.size+24) :
    b r M ≤ (units t P M:ℝ)/2^P ∧
    (units t P M:ℝ)/2^P ≤ b r M + 12*M*(1/(2:ℝ)^P) := by
  obtain ⟨hp,hm,hk,hsmall⟩ := schedule hM hP
  obtain ⟨a,c⟩ := exponential ht hr hg hp hk
  have hr0 : 0 < r := by linarith
  have hb : b r M ≤ 2 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    exact (right hr0 hu n).2
  have he : 0 ≤ 2*(M:ℝ)*mesh P := by have := (mesh_bounds P).1; positivity
  have hg' := abs_exp_sub_one_le (show |2*M*mesh P| ≤ 1 by rwa [abs_of_nonneg he])
  rw [abs_of_nonneg he] at hg'
  have hd := mul_le_mul_of_nonneg_right (abs_le.mp hg').2
    (show 0 ≤ 1+b r M by linarith [(reverse_step hr0 M).1])
  have hf := mul_le_mul_of_nonneg_left hb he
  unfold mesh at c hd hf
  constructor <;> linarith

#print axioms shift
#print axioms exponential
#print axioms logarithmic
#print axioms endpoint
end
end Periodic.CriticalPositive
