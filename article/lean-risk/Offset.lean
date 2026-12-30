import Hat
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Periodic.Offset
noncomputable section
open Taper
set_option maxHeartbeats 2400000

def Q (x : ℝ) := 35-84*x+70*x^2-20*x^3
def U (x : ℝ) := 1 + (2-x)/4 + ((2-x)/4)^2
def upper (z x : ℝ) := x^4 * Q (z*x) * U x
def avg (z : ℝ) := 16129/192 - 4603/16*z + 6433/18*z^2 - 2837/18*z^3

theorem exponential {v : ℝ} (hv : 0 ≤ v) (h : v ≤ 1/2) :
    Real.exp v ≤ 1+v+v^2 := by
  rcases hv.eq_or_lt with rfl|hp
  · simp
  let f := fun t : ℝ => (1+t+t^2)-Real.exp t
  let d := fun t : ℝ => (1+2*t)-Real.exp t
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have g := hasDerivAt_id' t
    apply (((g.const_add (1:ℝ)).add (g.pow 2)).sub (Real.hasDerivAt_exp t)).congr_deriv
    unfold d
    norm_num
  have hc : Continuous f := by unfold f;fun_prop
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f d hp hc.continuousOn (fun t _ => hd t)
  have hz : Real.exp t ≤ 1+2*t := by
    apply (Real.exp_bound_div_one_sub_of_interval ht.1.le (by linarith [ht.2])).trans
    rw [div_le_iff₀ (show 0 < 1-t by linarith [ht.2])]
    nlinarith [ht.1,ht.2]
  have hn : 0 ≤ d t := sub_nonneg.mpr hz
  rw [sub_zero,eq_div_iff hp.ne'] at e
  have hh := mul_nonneg hn hp.le
  rw [e] at hh
  unfold f at hh
  simpa using hh

/-- Primitive for the two halves of a triangular moment. -/
def primitive (n : ℕ) (x : ℝ) :=
  x^(n+2)/((n:ℝ)+2) + 2*(1+x)^(n+1)/((n:ℝ)+1) - (1+x)^(n+2)/((n:ℝ)+2)
def moment (n : ℕ) (x : ℝ) := x*x^n + (1-x)*(1+x)^n

theorem derivative (n : ℕ) (x : ℝ) : HasDerivAt (primitive n) (moment n x) x := by
  have h := hasDerivAt_id' x
  have h' := h.const_add (1:ℝ)
  have e := (((h.pow (n+2)).div_const ((n:ℝ)+2)).add
    (((h'.pow (n+1)).const_mul 2).div_const ((n:ℝ)+1))).sub
    ((h'.pow (n+2)).div_const ((n:ℝ)+2))
  apply e.congr_deriv
  unfold moment
  simp only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,Nat.add_sub_cancel,
    show n+2-1=n+1 by omega,mul_one,pow_succ]
  field_simp
  ring

/-- Integrate the polynomial upper bound exactly. -/
theorem average (z : ℝ) :
    (∫ t in (0:ℝ)..1, t*upper z t + (1-t)*upper z (1+t)) = avg z := by
  let a : ℝ := 245/4
  let b := -35/2-147*z
  let c := 35/16+42*z+245/2*z^2
  let d := -21/4*z-35*z^2-35*z^3
  let e := 35/8*z^2+10*z^3
  let f := -5/4*z^3
  let F := fun t : ℝ => a*primitive 4 t+b*primitive 5 t+c*primitive 6 t+
       d*primitive 7 t+e*primitive 8 t+f*primitive 9 t
  have hd (x : ℝ) : HasDerivAt F (x*upper z x + (1-x)*upper z (1+x)) x := by
    have h1 := ((derivative 4 x).const_mul a).add ((derivative 5 x).const_mul b)
    have h2 := (h1.add ((derivative 6 x).const_mul c)).add ((derivative 7 x).const_mul d)
    have h3 := (h2.add ((derivative 8 x).const_mul e)).add ((derivative 9 x).const_mul f)
    apply h3.congr_deriv
    unfold a b c d e f moment upper Q U
    ring
  have hc : Continuous (fun t => t*upper z t + (1-t)*upper z (1+t)) := by
    unfold upper Q U
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  unfold F a b c d e f primitive avg
  norm_num
  ring

theorem gap {z : ℝ} (h : z ≤ 1/8) : avg z < 3 * Q (2*z) := by
  let y := 1/8-z
  have hp : 0 ≤ y := sub_nonneg.mpr h
  have he : 3*Q (2*z)-avg z =
      2663/3072+127609/1152*y+52087/144*y^2+5803/18*y^3 := by
    unfold y Q avg
    ring
  exact sub_pos.mp (he.symm ▸ (by positivity : (0:ℝ) <
    2663/3072+127609/1152*y+52087/144*y^2+5803/18*y^3))

theorem at_height {k x : ℝ} (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 2) :
    cut (x/k) = x^4 * Q ((1/k)*x) / k^4 := by
  have hp : 0 < k := by linarith
  have hv : level (x/k) = x/k := by
    rw [level,max_eq_right (div_nonneg hx.1 hp.le),
        min_eq_right ((div_le_iff₀ hp).mpr (by linarith [hx.2]))]
  rw [cut,hv,septic]
  unfold Q
  ring

theorem point {a l k j x : ℝ} (ha : 0 < a) (_hl : 0 ≤ l) (hu : l ≤ 1/4)
    (hk : 2 ≤ k) (hj : j = 4*k+2) (hx : x ∈ Set.Icc (0:ℝ) 2) :
    density a l k (4*k+x) ≤ a * Real.exp (-(l*j)) / k^4 * upper (1/k) x := by
  have he : Real.exp (l * (2-x)) ≤ U x := by
    have hz : 0 ≤ 2-x := sub_nonneg.mpr hx.2
    apply (Real.exp_le_exp.mpr (show l*(2-x) ≤ (2-x)/4 by nlinarith)).trans
    exact exponential (by positivity) (by linarith [hx.1])
  have hf : Real.exp (-(l*(4*k+x))) ≤ Real.exp (-(l*j)) * U x := by
    rw [show -(l*(4*k+x)) = -(l*j)+l*(2-x) by rw [hj];ring, Real.exp_add]
    exact mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
  unfold density
  rw [add_sub_cancel_left]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf ha.le) (cut_mem _).1).trans ?_
  rw [at_height hk hx]
  unfold upper
  exact le_of_eq (by ring)

theorem left {a l k j : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    (hk : 8 ≤ k) (hj : j = 4*k+2) :
    mass (density a l k) (j-1) < 3/16 * density a l k j := by
  let c := a * Real.exp (-(l*j))/k^4
  let z := 1/k
  have hp := density_cont a l k
  have hc : Continuous (fun t : ℝ => t*density a l k (j-1-1+t)+(1-t)*density a l k (j-1+t)) := by
    fun_prop
  have hg : Continuous (fun t : ℝ => c * (t*upper z t+(1-t)*upper z (1+t))) := by
    unfold upper Q U
    fun_prop
  have hkp : 0 < k := by linarith
  have h2 : 2 ≤ k := by linarith
  have cp : 0 < c := by unfold c; positivity
  have hz : z ≤ 1/8 := by unfold z; rw [div_le_iff₀ hkp]; linarith
  calc
    _ ≤ ∫ t in (0:ℝ)..1, c * (t*upper z t+(1-t)*upper z (1+t)) := by
      apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
        (hg.intervalIntegrable _ _)
      intro t ht
      rcases ht with ⟨h0,h1⟩
      have L := mul_le_mul_of_nonneg_left (point ha hl hu h2 hj
        (show t ∈ Set.Icc (0:ℝ) 2 from ⟨h0,by linarith⟩)) h0
      have R := mul_le_mul_of_nonneg_left (point ha hl hu h2 hj
        (show 1+t ∈ Set.Icc (0:ℝ) 2 from ⟨by linarith,by linarith⟩)) (sub_nonneg.mpr h1)
      rw [show j-1-1+t = 4*k+t by linarith,show j-1+t = 4*k+(1+t) by linarith]
      apply (add_le_add L R).trans
      unfold c z
      exact le_of_eq (by ring)
    _ = c * avg z := by rw [intervalIntegral.integral_const_mul,average]
    _ < c * (3*Q (2*z)) := mul_lt_mul_of_pos_left (gap hz) cp
    _ = 3/16 * density a l k j := by
      rw [density,show j-4*k = 2 by linarith,at_height h2 (show (2:ℝ) ∈ Set.Icc (0:ℝ) 2 by constructor <;> norm_num)]
      unfold c z
      rw [mul_comm (1/k) 2]
      ring

/-- In the entire slow range the offset-two height is strictly reduced
once k ≥ 8. The offset-three identity therefore holds at its sharp start. -/
theorem strict {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    {k : ℕ} (hk : 8 ≤ k) :
    heights a l k (4*k+2) < 3/32 * samples a l k (4*k+2) := by
  let j := 4*k+2
  have hj : (j:ℝ) = 4*(k:ℝ)+2 := by unfold j; norm_cast
  have h : hats a l k (j-1) < 3/16 * samples a l k j := by
    unfold hats samples
    rw [Nat.cast_sub (show 1 ≤ j by unfold j; omega),Nat.cast_one]
    exact left ha hl hu (by exact_mod_cast hk) hj
  have t : heights a l k j ≤ hats a l k (j-1)/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  change heights a l k j < 3/32 * samples a l k j
  linarith

#print axioms exponential
#print axioms derivative
#print axioms average
#print axioms gap
#print axioms at_height
#print axioms point
#print axioms left
#print axioms strict
end
end Periodic.Offset
