import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Quantitative fixed-tail comparison. The proofs separate the analytic
gap estimates from their aggregation and the one-dimensional extremum. -/
noncomputable section
namespace Filter73.Tail
open Finset Real
set_option maxHeartbeats 1000000

/-- A height change at the last free node can only increase the
preceding nodal charge by the depression times the jump increment. -/
theorem nodal {D d h : ℝ} (x : ℝ) (hD : 0 ≤ D) (hh : 0 ≤ h) :
    D * max (-(x+h/2)) 0 + d*(x+h/2) ≤ D*max (-x) 0 + d*x + d*h/2 := by
  have hl : max (-(x+h/2)) 0 ≤ max (-x) 0 :=
    max_le_max (by linarith) le_rfl
  linarith [mul_le_mul_of_nonneg_left hl hD]

/-- Cost of correcting a negative jump at the first adjustable end. -/
theorem heightCharge {μ p h d : ℝ} (hu : 0 < μ) (hh : 0 ≤ h) (hle : h ≤ p)
    (hg : 5*μ*d/24 ≤ p-h) :
    4*h^2/μ + d*h/2 ≤ 4*p^2/μ := by
  have hp : 0 ≤ p := hh.trans hle
  have h1 := mul_le_mul_of_nonneg_right hg hh
  have h2 := mul_le_mul_of_nonneg_left hle hp
  have h3 := mul_le_mul_of_nonneg_right hle hh
  field_simp
  linarith

/-- Summing the energy lower bound on the suffix. -/
theorem discount {ι : Type*} (s : Finset ι) (p u d : ι → ℝ)
    (hu : ∀ i ∈ s, 0 < u i)
    (h : (∑ i ∈ s, u i * (d i)^2)/4 ≤ ∑ i ∈ s, p i * d i) :
    ∑ i ∈ s, p i * d i ≤ 4 * ∑ i ∈ s, (p i)^2 / u i := by
  have w (i) (hi : i ∈ s) :
      p i*d i ≤ (1/8)*(u i*(d i)^2) + 2*((p i)^2/u i) := by
    have := hu i hi
    field_simp
    nlinarith [sq_nonneg (u i*d i - 4*p i)]
  have hw := sum_le_sum w
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hw
  linarith

/-- The gain at the incoming second switch when the child is positive. -/
theorem knotMove {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2) :
    7/4+t/2 ≤ 2-3/(3+t)+(3+t)/4 := by
  have h : 0 < 3+t := by linarith
  field_simp
  nlinarith

def factor (c s : ℝ) : ℝ :=
  exp (-(13*s/12)) * (c/(c+s)) *
  (3/2 * ((1-exp (-(s/2))/5)/(1+exp (-(s/2))/5))) *
  ((1-exp (-(s/2)))/(s/2))

theorem envelope {c s : ℝ} (hc : 3 ≤ c) (hs : 0 < s) :
    exp (-(2*s)) ≤ factor c s ∧ factor c s ≤ exp (-(5*s/6)) := by
  let u := exp (-(s/2))
  have he : u ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hu : 0 < u := exp_pos _
  have hl : 1-s/2 ≤ u := by unfold u; linarith [add_one_le_exp (-(s/2))]
  have hw : 0 < 1+u/5 := by linarith
  have hq : 1 ≤ 3/2*((1-u/5)/(1+u/5)) := by
    field_simp
    linarith
  have hr : 3/2*((1-u/5)/(1+u/5)) ≤ exp (s/4) := by
    apply le_trans _ (add_one_le_exp (s/4))
    field_simp
    nlinarith
  have hv : u ≤ (1-u)/(s/2) := by
    rw [le_div_iff₀ (by positivity : 0 < s/2)]
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (s/2)) hu.le
    have e : exp (s/2)*u=1 := by unfold u; rw [← exp_add,add_neg_cancel,exp_zero]
    linarith
  have ha : (1-u)/(s/2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : 0 < s/2)]
    linarith
  have hp : 0 < c := by linarith
  have ht : exp (-(s/3)) ≤ c/(c+s) := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity : 0 < c+s)]
    nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (s/3)) hp.le]
  have hb : c/(c+s) ≤ 1 := (div_le_one (by positivity : 0 < c+s)).mpr (by linarith)
  unfold factor
  constructor
  · have lo := mul_le_mul_of_nonneg_left ht (exp_pos (-(13*s/12))).le
    have lo' := mul_le_mul lo hq zero_le_one (by positivity)
    have lo'' := mul_le_mul lo' hv hu.le ((by positivity : 0 ≤ exp (-(13*s/12)) *
      exp (-(s/3))*1).trans lo')
    apply le_trans _ lo''
    unfold u
    rw [mul_one, ← exp_add, ← exp_add, exp_le_exp]
    linarith
  · have hi := mul_le_mul_of_nonneg_left hb (exp_pos (-(13*s/12))).le
    have hi' := mul_le_mul hi hr (by linarith) (by positivity)
    have hi'' := mul_le_mul hi' ha (hu.le.trans hv) (by positivity)
    apply le_trans hi''
    rw [mul_one, mul_one, ← exp_add, exp_le_exp]
    linarith


def κ (c : ℝ) := exp (-(c/12)) * (4/5)^2 / (4*c)

def tail (N z : ℝ) :=
  exp (-((N+1)*z)) * (exp (-(z/12)) * (1-exp (-(z/2)))^2 *
    (1-5*exp (-(z/2)))/(2*z)) / (1-exp (-z))

private theorem alg {u c s : ℝ} (hu : 0 < u) (hv : u < 1)
    (hc : 3 ≤ c) (hs : 0 < s) :
    (1/25)*((1-u/5)^2 * (1-5*(u/5))/(2*(c+s))) / (1-u/5*(u/5)) =
    s*((4/5)^2/(4*c))/24*(c/(c+s))*
      (3/2*((1-u/5)/(1+u/5)))*((1-u)/(s/2)) := by
  have h1 : 0 < 1-u/5*(u/5) := by nlinarith
  have h2 : 0 < c := by linarith
  rw [div_eq_iff h1.ne']
  field_simp
  ring

theorem factorization (N : ℝ) {c s : ℝ} (hc : 3 ≤ c) (hs : 0 < s)
    (h : exp (-(c/2)) = 1/5) :
    tail N (c+s) = exp (-(N*c))*(s*exp (-(N*s)))*κ c/24*factor c s := by
  let u := exp (-(s/2))
  have hu : 0 < u := exp_pos _
  have hv : u < 1 := exp_lt_one_iff.mpr (by linarith)
  have h1 : exp (-((c+s)/2)) = u/5 := by
    rw [show -((c+s)/2) = -(c/2)+ -(s/2) by ring, exp_add, h]
    unfold u
    ring
  have h2 : exp (-(c+s)) = u/5*(u/5) := by
    rw [show -(c+s) = -((c+s)/2) + -((c+s)/2) by ring,exp_add,h1]
  have h3 : exp (-((N+1)*(c+s)))*exp (-((c+s)/12)) =
      exp (-(N*c))*exp (-(N*s))*exp (-(c/12))*exp (-(13*s/12))*(1/25) := by
    have h4 : exp (-c) = 1/25 := by
      rw [show -c = -(c/2)+ -(c/2) by ring,exp_add,h]
      norm_num
    rw [← h4, ← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  unfold tail κ factor
  rw [h1,h2]
  have h5 := alg hu hv hc hs
  calc
    _ = (exp (-((N+1)*(c+s)))*exp (-((c+s)/12))) *
      (((1-u/5)^2 * (1-5*(u/5))/(2*(c+s))) / (1-u/5*(u/5))) := by ring
    _ = _ := by
      rw [h3, mul_assoc, ← mul_div_assoc, h5]
      unfold u
      ring

theorem peak {n s : ℝ} (hn : 0 < n) :
    s * exp (-(n*s)) ≤ exp (-1) / n := by
  rw [le_div_iff₀ hn]
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (n*s-1)) (exp_pos (-(n*s))).le
  rw [← exp_add,show n*s-1 + -(n*s) = -1 by ring] at h
  linarith


theorem upper {N c s : ℝ} (hn : 0 < N) (hc : 3 ≤ c) (hs : 0 < s)
    (h : exp (-(c/2)) = 1/5) :
    tail N (c+s) ≤ exp (-(N*c))*(exp (-1)/(N+5/6))*κ c/24 := by
  have ht : 0 < c := by linarith
  have hk : 0 < κ c := by unfold κ; positivity
  rw [factorization N hc hs h]
  apply le_trans (mul_le_mul_of_nonneg_left (envelope hc hs).2 (by positivity))
  have hp := peak (s := s) (show 0 < N+5/6 by positivity)
  rw [show -((N+5/6)*s) = -(N*s) + -(5*s/6) by ring,exp_add] at hp
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ exp (-(N*c))*κ c by positivity)]

theorem lower {N c : ℝ} (hn : 0 < N) (hc : 3 ≤ c)
    (h : exp (-(c/2)) = 1/5) :
    exp (-(N*c))*(exp (-1)/N)*κ c/24*exp (-(2/N)) ≤ tail N (c+1/N) := by
  have ht : 0 < c := by linarith
  have hs : 0 < 1/N := by positivity
  have hk : 0 < κ c := by unfold κ; positivity
  rw [factorization N hc hs h, mul_one_div,div_self hn.ne',
      show 1/N*exp (-1) = exp (-1)/N by ring,
      show 2/N = 2*(1/N) by ring]
  exact mul_le_mul_of_nonneg_left (envelope hc hs).1 (by positivity)

#print axioms nodal
#print axioms heightCharge
#print axioms discount
#print axioms knotMove
#print axioms envelope
#print axioms factorization
#print axioms peak
#print axioms upper
#print axioms lower
end Filter73.Tail
