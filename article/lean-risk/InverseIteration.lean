import CriticalChains
namespace Periodic.InverseIteration
noncomputable section
set_option maxHeartbeats 1000000
variable {q δ : ℝ} {e : ℕ → ℝ} {r p : ℕ}

def unit (p : ℕ) : ℝ := 1/2^p

theorem unit_pos (p : ℕ) : 0 < unit p := by unfold unit; positivity
theorem unit_le (p : ℕ) : unit p ≤ 1 :=
  (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem finite_bound (hq : 0 ≤ q) (hu : q ≤ 1/8) (hd : 0 ≤ δ) (he : e 0 ≤ 3)
    (hs : ∀ i < r, e (i+1) ≤ q*e i+δ) : e r ≤ 3*q^r + 2*δ := by
  induction r with
  | zero => rw [pow_zero]; linarith
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left (ih fun i hi => hs i (by omega)) hq
    rw [pow_succ]
    linarith only [hs n (by omega),h1,mul_le_mul_of_nonneg_right hu hd,hd]

/-- A precision schedule may stop when the geometric factor reaches
    one sixteenth of the requested unit. Extra slack is explicit. -/
theorem extra (hq : 0 ≤ q) (hu : q ≤ 1/8) (hd : δ ≤ unit p/16) (he : e 0 ≤ 3)
    (hs : ∀ i < r, e (i+1) ≤ q*e i+δ) (hr : q^r ≤ unit p/16) :
    e r ≤ (5/16)*unit p := by
  have h : 0 ≤ unit p/16 := by have := unit_pos p; positivity
  have h' := finite_bound hq hu h he (r := r) (fun i hi =>
    (hs i hi).trans (add_le_add_right hd _))
  linarith only [h',hr]

theorem requested (hq : 0 ≤ q) (hu : q ≤ 1/8) (hd : δ ≤ unit p/16) (he : e 0 ≤ 3)
    (hs : ∀ i < r, e (i+1) ≤ q*e i+δ) (hr : q^r ≤ unit p/16) :
    e r ≤ unit p := by
  linarith only [extra hq hu hd he hs hr,unit_pos p]

theorem enough (hq : 0 ≤ q) (hu : q ≤ 1/8) (hr : p+4 ≤ 3*r) :
    q^r ≤ unit p/16 := by
  apply (pow_le_pow_left₀ hq hu r).trans
  have h : (2:ℝ)^(p+4) ≤ 2^(3*r) :=
    pow_le_pow_right₀ (by norm_num) hr
  rw [pow_add,pow_mul] at h
  rw [unit,div_pow,one_pow]
  field_simp
  norm_num at h ⊢
  exact h

#print axioms unit_pos
#print axioms unit_le
#print axioms finite_bound
#print axioms extra
#print axioms requested
#print axioms enough
end
end Periodic.InverseIteration

