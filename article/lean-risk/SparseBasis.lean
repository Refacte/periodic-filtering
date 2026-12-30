import Local
namespace Periodic.SparseBasis
noncomputable section
open Set MeasureTheory
set_option maxHeartbeats 2700000

def cut := Real.sqrt 2 / 2
def kappa := 1 + Real.sqrt 2
def wave (a t : ℝ) := if t ≤ cut then a else -a

theorem root_sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)

theorem place : 0 ≤ cut ∧ cut ≤ 1 := by
  unfold cut
  constructor
  · positivity
  · nlinarith [root_sq]

theorem peak (t : ℝ) : |wave kappa t| = kappa := by
  have h : 0 ≤ kappa := by unfold kappa; positivity
  unfold wave
  split <;> simp [abs_of_nonneg h]

theorem split (a : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun t => f t * wave a t) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, f t * wave a t) =
      (∫ t in (0:ℝ)..cut, f t) * a + (∫ t in cut..1, f t) * (-a) := by
  have x : EqOn (fun t => f t * wave a t) (fun t => f t*a) (uIoc 0 cut) := by
    rw [uIoc_of_le place.1]
    intro t ht
    exact congrArg (fun q => f t*q) (if_pos ht.2)
  have y : EqOn (fun t => f t * wave a t) (fun t => f t*(-a)) (uIoc cut 1) := by
    rw [uIoc_of_le place.2]
    intro t ht
    exact congrArg (fun q => f t*q) (if_neg (not_le.mpr ht.1))
  have l := ((hf.intervalIntegrable (μ := volume) 0 cut).mul_const a).congr x.symm
  have r := ((hf.intervalIntegrable (μ := volume) cut 1).mul_const (-a)).congr y.symm
  refine ⟨l.trans r, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals l r,
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall x),
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall y),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]

theorem left (a : ℝ) :
    (∫ t in (0:ℝ)..1, (1-t) * wave a t) = (Real.sqrt 2-1)*a := by
  rw [(split a (continuous_const.sub continuous_id' : Continuous (fun t : ℝ => 1-t))).2,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id,integral_id,
    smul_eq_mul, smul_eq_mul, cut]
  linarith only [congrArg (fun x : ℝ => x*a) root_sq]

theorem right (a : ℝ) :
    (∫ t in (0:ℝ)..1, t * wave a t) = 0 := by
  rw [(split a (continuous_id' : Continuous (fun t : ℝ => t))).2, integral_id,integral_id,cut]
  linarith only [congrArg (fun x : ℝ => x*a) root_sq]

theorem unit_left : (∫ t in (0:ℝ)..1, (1-t)*wave kappa t) = 1 := by
  rw [left, kappa]
  linarith only [root_sq]

def test (f : ℝ → ℝ) (t : ℝ) :=
  (1-t)*f t + (1-Real.sqrt 2)*(t*f t)

theorem dual (f : ℝ → ℝ)
    (l : IntervalIntegrable (fun t => (1-t)*f t) volume 0 1)
    (r : IntervalIntegrable (fun t => t*f t) volume 0 1) :
    IntervalIntegrable (test f) volume 0 1 ∧
    (∫ t in (0:ℝ)..1, test f t) =
    (∫ t in (0:ℝ)..1, (1-t)*f t)+(1-Real.sqrt 2)*(∫ t in (0:ℝ)..1, t*f t) := by
  unfold test
  exact ⟨l.add (r.const_mul _), by
    rw [intervalIntegral.integral_add l (r.const_mul _), intervalIntegral.integral_const_mul]⟩

theorem support {f : ℝ → ℝ} {a t : ℝ} (h : |f t| ≤ a) :
    test f t ≤ test (wave a) t := by
  have g : (1-Real.sqrt 2*t)*f t ≤ (1-Real.sqrt 2*t)*wave a t := by
    unfold wave cut
    have p := Real.sqrt_nonneg 2
    split
    · next h' =>
      have u := mul_le_mul_of_nonneg_left h' p
      apply mul_le_mul_of_nonneg_left (abs_le.mp h).2
      linarith only [root_sq,u]
    · next h' =>
      have u := mul_le_mul_of_nonneg_left (le_of_not_ge h') p
      apply mul_le_mul_of_nonpos_left (abs_le.mp h).1
      linarith only [root_sq,u]
  unfold test
  linarith only [g]

/-- Optimal uniform bound for any single-row moment correction. -/
theorem optimal {f : ℝ → ℝ} {a : ℝ}
    (l : IntervalIntegrable (fun t => (1-t)*f t) volume 0 1)
    (r : IntervalIntegrable (fun t => t*f t) volume 0 1)
    (h : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ a)
    (hl : (∫ t in (0:ℝ)..1, (1-t)*f t) = 1)
    (hr : (∫ t in (0:ℝ)..1, t*f t) = 0) : kappa ≤ a := by
  have b := dual (wave a) (split a (continuous_const.sub continuous_id')).1
    (split a continuous_id').1
  have c := dual f l r
  have m := intervalIntegral.integral_mono_on zero_le_one c.1 b.1
    (fun t ht => support (h t ht))
  rw [c.2,b.2,hl,hr,left,right] at m
  have q := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 1+Real.sqrt 2)
  unfold kappa
  linarith only [q,congrArg (fun x : ℝ => x*a) root_sq]

theorem reduced {u v t r δ θ : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1-2*θ)
    (hr : |r| ≤ δ) (hs : 0 < θ) :
    |(2*θ*(u-r*wave kappa t)+kappa*δ*v)/(2*θ+kappa*δ)| ≤ 1 := by
  have hd := (abs_nonneg r).trans hr
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  rw [abs_div,abs_of_pos (show 0 < 2*θ+kappa*δ by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < 2*θ+kappa*δ)).2
  apply (abs_add_le _ _).trans
  rw [abs_mul (2*θ) (u-r*wave kappa t),abs_mul (kappa*δ) v,abs_of_pos (show 0 < 2*θ by positivity),
    abs_of_nonneg (show 0 ≤ kappa*δ by positivity)]
  have e := abs_sub u (r*wave kappa t)
  rw [abs_mul,peak] at e
  have b := e.trans (add_le_add hu (mul_le_mul_of_nonneg_right hr hk))
  linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*θ),
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ kappa*δ)]

theorem reduced_cost {D E F U δ θ : ℝ} (hu : 0 ≤ U) (hd : 0 ≤ δ) (ht : 0 < θ)
    (center : D-E ≤ 2*U)
    (lower : 2*θ*D+kappa*δ*E-2*θ*kappa*δ*U ≤ (2*θ+kappa*δ)*F) :
    D-F ≤ kappa*(1+θ)*U*δ/θ := by
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  apply (le_div_iff₀ ht).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*θ+kappa*δ)
  linarith only [mul_le_mul_of_nonneg_left lower ht.le,
    mul_le_mul_of_nonneg_left center (by positivity : 0 ≤ kappa*δ*θ),
    show 0 ≤ kappa^2*δ^2*U*(1+θ) by positivity]

#print axioms root_sq
#print axioms place
#print axioms peak
#print axioms split
#print axioms left
#print axioms right
#print axioms unit_left
#print axioms dual
#print axioms support
#print axioms optimal
#print axioms reduced
#print axioms reduced_cost
end
end Periodic.SparseBasis
