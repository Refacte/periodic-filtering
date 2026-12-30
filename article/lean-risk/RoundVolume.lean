import LogScale
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Periodic.RoundVolume
noncomputable section
open Set Real
set_option maxHeartbeats 2300000

theorem rises {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (d : ∀ x ∈ Icc 0 t, HasDerivAt f (g x) x)
    (h : ∀ x ∈ Icc 0 t, 0 ≤ g x) : f 0 ≤ f t := by
  rcases ht.eq_or_lt with e|p
  · rw [e]
  have c : ContinuousOn f (Icc 0 t) := fun x hx =>
    (d x hx).continuousAt.continuousWithinAt
  obtain ⟨x,hx,r⟩ := exists_hasDerivAt_eq_slope f g p c
    (fun x hx => d x (Ioo_subset_Icc_self hx))
  have m := h x (Ioo_subset_Icc_self hx)
  rw [r] at m
  have k := (le_div_iff₀ (by linarith : 0 < t-0)).mp m
  linarith only [k]

theorem slope {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    0 ≤ log (1+t)-log (1-t)-2*t := by
  let f (x : ℝ) := log (1+x)-log (1-x)-2*x
  let g (x : ℝ) := 1/(1+x)-(-1)/(1-x)-2
  have d : ∀ x ∈ Icc 0 t, HasDerivAt f (g x) x := by
    intro x hx
    have a : 0 < 1+x := by linarith [hx.1]
    have b : 0 < 1-x := by linarith [hx.2]
    have i := hasDerivAt_id' x
    have p := ((i.const_add (1:ℝ)).log a.ne').sub ((i.const_sub (1:ℝ)).log b.ne')
    simpa [f,g] using p.sub (i.const_mul (2:ℝ))
  have h : ∀ x ∈ Icc 0 t, 0 ≤ g x := by
    intro x hx
    have a : 0 < 1+x := by linarith [hx.1]
    have b : 0 < 1-x := by linarith [hx.2]
    dsimp [g]
    field_simp
    linarith only [sq_nonneg x]
  simpa [f] using rises ht d h

theorem entropy {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    t^2 ≤ (1-t)*log (1-t)+(1+t)*log (1+t) := by
  let f (x : ℝ) := (1-x)*log (1-x)+(1+x)*log (1+x)-x^2
  let g (x : ℝ) := log (1+x)-log (1-x)-2*x
  have d : ∀ x ∈ Icc 0 t, HasDerivAt f (g x) x := by
    intro x hx
    have a : 0 < 1+x := by linarith [hx.1]
    have b : 0 < 1-x := by linarith [hx.2]
    have i := hasDerivAt_id' x
    have p := i.const_add (1:ℝ)
    have q := i.const_sub (1:ℝ)
    have u := ((q.mul (q.log b.ne')).add (p.mul (p.log a.ne'))).sub (i.pow 2)
    convert u using 1
    dsimp [g]
    field_simp
    ring
  have aux := rises ht d (fun _ hx => slope hx.1 (hx.2.trans_lt ht'))
  simpa [f] using aux

def ideal (d : ℝ) :=
  -((d-1)/2)*log (1-1/d)-((d+1)/2)*log (1+1/d)

theorem standard {d : ℝ} (hd : 2 ≤ d) : ideal d ≤ -(1/(2*d)) := by
  have p : 0 < d := by linarith
  have t := entropy (by positivity : 0 ≤ 1/d)
    ((div_lt_one p).2 (by linarith))
  have k := mul_le_mul_of_nonneg_left t (show 0 ≤ d/2 by positivity)
  dsimp [ideal]
  field_simp at k ⊢
  linarith only [k]

/-- Log volume including both the radius and the metric correction. -/
theorem total {d : ℝ} (hd : 2 ≤ d) :
    ideal d + d*log (1+1/(8*d^2)) + (d/2)*log (1+1/(8*d^2))
      < -(1/(4*d)) := by
  have p : 0 < d := by linarith
  have u := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < 1+1/(8*d^2) by positivity)) p.le
  have v := standard hd
  have w : d*(1+1/(8*d^2)-1) = 1/(8*d) := by field_simp; ring
  rw [w] at u
  field_simp at u v ⊢
  linarith only [u,v]

#print axioms rises
#print axioms slope
#print axioms entropy
#print axioms standard
#print axioms total
end
end Periodic.RoundVolume
