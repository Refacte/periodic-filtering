import Local
namespace Periodic.RowWave
open Set MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000
variable {x y l r c : ℝ} {f : ℝ → ℝ}

def wave (c t : ℝ) := if t ≤ c then (1:ℝ) else -1
def good (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ 1) ∧ IntervalIntegrable f volume 0 1 ∧
  IntervalIntegrable (fun t => t*f t) volume 0 1
def total (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, f t
def right (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, t*f t
def first (f : ℝ → ℝ) := ∫ t in (0:ℝ)..1, (1-t)*f t

theorem decompose (h : good f) : first f = total f-right f := by
  unfold first total right
  rw [← intervalIntegral.integral_sub h.2.1 h.2.2]
  congr 1
  ext t
  ring

theorem split (a : 0 ≤ c) (b : c ≤ 1) {g : ℝ → ℝ} (h : Continuous g) :
    IntervalIntegrable (fun t => g t*wave c t) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, g t*wave c t) =
      (∫ t in (0:ℝ)..c, g t) - (∫ t in c..1, g t) := by
  have x : EqOn (fun t => g t*wave c t) g (uIoc 0 c) := by
    rw [uIoc_of_le a]
    intro t ht
    simp [wave,ht.2]
  have y : EqOn (fun t => g t*wave c t) (fun t => -g t) (uIoc c 1) := by
    rw [uIoc_of_le b]
    intro t ht
    simp [wave,not_le.mpr ht.1]
  have u := (h.intervalIntegrable (μ := volume) 0 c).congr x.symm
  have v := (h.intervalIntegrable (μ := volume) c 1).neg.congr y.symm
  refine ⟨u.trans v, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals u v,
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall x),
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall y),
      intervalIntegral.integral_neg,sub_eq_add_neg]

theorem wave_moments (a : 0 ≤ c) (b : c ≤ 1) :
    good (wave c) ∧ total (wave c) = 2*c-1 ∧ right (wave c) = c^2-1/2 := by
  have p := split a b (continuous_const (y:=(1:ℝ)))
  have q := split a b (continuous_id' : Continuous (fun t : ℝ => t))
  simp only [one_mul,intervalIntegral.integral_const,smul_eq_mul] at p
  refine ⟨⟨?_,p.1,q.1⟩,?_,?_⟩
  · intro t _
    unfold wave
    split <;> norm_num
  · unfold total
    rw [p.2]
    ring
  unfold right
  rw [q.2,integral_id,integral_id]
  ring

theorem negative (h : good f) :
    good (fun t => -f t) ∧ total (fun t => -f t) = -total f ∧
    right (fun t => -f t) = -right f := by
  refine ⟨⟨fun t ht => by simpa using h.1 t ht,h.2.1.neg,?_⟩,?_,?_⟩
  · simpa only [mul_neg] using h.2.2.neg
  · exact intervalIntegral.integral_neg
  simp only [right,mul_neg,intervalIntegral.integral_neg]

theorem support (h : good f) (a : 0 ≤ c) (b : c ≤ 1) :
    c*total f-right f ≤ c^2-c+1/2 := by
  obtain ⟨p,m,w⟩ := wave_moments a b
  have t := intervalIntegral.integral_mono_on zero_le_one
    ((h.2.1.const_mul c).sub h.2.2) ((p.2.1.const_mul c).sub p.2.2)
    (fun t ht => by
      change c*f t-t*f t ≤ c*wave c t-t*wave c t
      rw [← sub_mul,← sub_mul]
      unfold wave
      by_cases z : t ≤ c
      · rw [if_pos z]
        exact mul_le_mul_of_nonneg_left (abs_le.mp (h.1 t ht)).2 (sub_nonneg.mpr z)
      rw [if_neg z]
      exact mul_le_mul_of_nonpos_left (abs_le.mp (h.1 t ht)).1 (sub_nonpos.mpr (le_of_not_ge z)))
  rw [intervalIntegral.integral_sub (h.2.1.const_mul c) h.2.2,
    intervalIntegral.integral_sub (p.2.1.const_mul c) p.2.2,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at t
  change c*total f-right f ≤ c*total (wave c)-right (wave c) at t
  rw [m,w] at t
  linarith only [t]

theorem square (h : good f) : (total f+1)^2 ≤ 4*(right f+1/2) := by
  have v := intervalIntegral.abs_integral_le_integral_abs (μ:=volume) (f:=f) (zero_le_one : (0:ℝ) ≤ 1)
  have g := intervalIntegral.integral_mono_on zero_le_one h.2.1.abs
    (show IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 from intervalIntegrable_const) h.1
  have k : |total f| ≤ 1 := by simpa [total] using v.trans g
  rw [abs_le] at k
  linarith only [support (c:=(total f+1)/2) h (by linarith) (by linarith)]

#print axioms decompose
#print axioms split
#print axioms wave_moments
#print axioms negative
#print axioms support
#print axioms square
end
end Periodic.RowWave
