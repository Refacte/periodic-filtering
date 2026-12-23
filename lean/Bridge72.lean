import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A direct curvature comparison for exponential secants on the alternating mesh.
A cubic with second derivative tangent to the exponential at the centroid
gives the full Jensen lower bound on the exterior secant error. The final
theorems deal with the actual translated primitive and its two extrapolated
line values, with arbitrary positive exposure and any bridge location.
-/
noncomputable section
namespace FilterBridge
open Real Set
set_option maxHeartbeats 1200000

private def cubic (c x : ℝ) := exp c * ((1-c)*x^2/2+x^3/6)

private theorem cv (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => exp x - cubic c x) := by
  have hd : deriv (fun x : ℝ => exp x - cubic c x) =
      fun x => exp x - exp c * ((1-c)*x + x^2/2) := by
    funext x
    apply HasDerivAt.deriv
    unfold cubic
    have h := hasDerivAt_id' x
    convert (hasDerivAt_exp x).sub ((((h.pow 2).const_mul (1-c)).div_const 2).add
      ((h.pow 3).div_const 6) |>.const_mul (exp c)) using 1
    ring
  apply convexOn_of_deriv2_nonneg' convex_univ
  · unfold cubic
    fun_prop
  · rw [hd]
    fun_prop
  · intro x _
    have hd2 : deriv (fun x : ℝ => exp x - exp c * ((1-c)*x + x^2/2)) x =
        exp x - exp c * (1-c+x) := by
      apply HasDerivAt.deriv
      have h := hasDerivAt_id' x
      convert (hasDerivAt_exp x).sub (((h.const_mul (1-c)).add
        ((h.pow 2).div_const 2)).const_mul (exp c)) using 1
      ring
    change 0 ≤ deriv (deriv (fun x : ℝ => exp x - cubic c x)) x
    rw [hd, hd2]
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x-c)) (exp_pos c).le
    rw [← exp_add, show c+(x-c) = x by ring] at he
    linarith only [he]

/-- Secant extrapolation at coordinate zero, through coordinates u and v,
of the exponential with affine exponent k + δx. -/
def value (k δ u v : ℝ) :=
  (v * exp (k+u*δ) - u * exp (k+v*δ))/(v-u)

/-- The exact centroid lower bound on an extrapolation error. Both orientations
are covered, without a sign restriction on the rate or the position. -/
theorem extrapolation (k δ : ℝ) {u v : ℝ} (hu : 0 < u) (hv : u < v) :
    u*v*δ^2/2 * exp (k+(u+v)*δ/3) ≤ exp k - value k δ u v := by
  have hp : 0 < v := hu.trans hv
  let c := k+(u+v)*δ/3
  have hc := (cv c).2 (mem_univ k) (mem_univ (k+v*δ))
    (show 0 ≤ (v-u)/v by exact div_nonneg (by linarith) hp.le)
    (show 0 ≤ u/v by positivity)
    (show (v-u)/v+u/v = 1 by field_simp; ring)
  simp only [smul_eq_mul] at hc
  rw [show (v-u)/v*k+u/v*(k+v*δ) = k+u*δ by field_simp; ring] at hc
  have hj := mul_le_mul_of_nonneg_left hc hp.le
  have he : v*((v-u)/v*(exp k-cubic c k)+
      u/v*(exp (k+v*δ)-cubic c (k+v*δ))) =
      (v-u)*(exp k-cubic c k)+u*(exp (k+v*δ)-cubic c (k+v*δ)) := by
    field_simp
  rw [he] at hj
  have hs : (v-u)*cubic c k+u*cubic c (k+v*δ)-v*cubic c (k+u*δ) =
      (v-u)*(u*v*δ^2/2 * exp c) := by
    unfold cubic c
    ring
  change u*v*δ^2/2 * exp c ≤ exp k - value k δ u v
  unfold value
  rw [le_sub_comm, div_le_iff₀ (sub_pos.mpr hv)]
  linarith only [hj,hs]

private theorem quadratic :
    ConvexOn ℝ (Iic (0:ℝ)) (fun x => x^2/2 - exp x) := by
  have hd : deriv (fun x : ℝ => x^2/2 - exp x) = fun x => x - exp x := by
    funext x
    apply HasDerivAt.deriv
    simp only [pow_two]
    convert (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2).sub
      (Real.hasDerivAt_exp x) using 1
    ring
  apply convexOn_of_deriv2_nonneg' (convex_Iic _)
  · fun_prop
  · rw [hd]
    fun_prop
  · intro x hx
    have h : deriv (fun x : ℝ => x - exp x) x = 1 - exp x :=
      ((hasDerivAt_id' x).sub (Real.hasDerivAt_exp x)).deriv
    change 0 ≤ deriv (deriv (fun x : ℝ => x^2/2 - exp x)) x
    rw [hd, h]
    exact sub_nonneg.mpr (exp_le_one_iff.mpr hx)

/-- Chord loss of the normalized exponential throughout a unit interval. -/
theorem chord {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : s ≤ 1) :
    (1-s)*exp 0 + s*exp (-r) - exp (-s*r) ≤ s*(1-s)*r^2/2 := by
  have h := quadratic.2 (show (0:ℝ) ∈ Iic (0:ℝ) from (le_refl (0:ℝ)))
    (show -r ∈ Iic (0:ℝ) from neg_nonpos.mpr hr)
    (sub_nonneg.mpr ht) hs (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1-s)*0 + s*(-r) = -s*r by ring] at h
  linarith only [h]

/-- The rational barrier used on regular and perturbed bridges. -/
theorem barrier {q : ℝ} (hq : 0 < q) :
    7089/10000 < (385/1000)*q + (467/1000)/q^3 := by
  let c : ℝ := 3*(7089/10000)/(4*(385/1000))
  have hc : 0 < c := by unfold c; norm_num
  have he : 385/1000*q^4 - 7089/10000*q^3 + 467/1000 =
      (385/1000)*(q-c)^2*(q^2 + 2*c*q/3 + c^2/3) + (467/1000-385/3000*c^4) := by
    unfold c
    ring
  have hp : 0 < 467/1000-385/3000*c^4 := by unfold c; norm_num
  have hx : 0 ≤ (385/1000)*(q-c)^2*(q^2 + 2*c*q/3 + c^2/3) := by positivity
  rw [add_comm ((385:ℝ)/1000*q), ← sub_lt_iff_lt_add,lt_div_iff₀ (by positivity : 0 < q^3)]
  linarith only [he,hp,hx]

private theorem lower {r u v : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : u < v)
    (hm : 2*(385/1000)^2 ≤ u*v) (hd : 5/3 ≤ u+v) :
    r^2*((385/1000)*exp (5*r/18))^2 ≤ exp 0 - value 0 r u v := by
  apply le_trans _ (extrapolation 0 r hu hv)
  have he : (exp (5*r/18))^2 ≤ exp (0+(u+v)*r/3) := by
    rw [sq, ← exp_add]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hd hr.le]
  rw [mul_pow]
  have hi : r^2*(385/1000)^2 ≤ u*v*r^2/2 := by
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg r)]
  rw [← mul_assoc]
  exact mul_le_mul hi he (sq_nonneg _) (by positivity)

private theorem upper (r : ℝ) :
    r^2*((467/1000)/(exp (5*r/18))^3)^2 ≤ exp (-r) - value (-r) (-r) (1/4) (7/4) := by
  apply le_trans _ (extrapolation (-r) (-r) (show (0:ℝ) < 1/4 by norm_num)
    (show (1:ℝ)/4 < 7/4 by norm_num))
  have he : exp (-r+((1:ℝ)/4+7/4)*(-r)/3) = ((exp (5*r/18))^3)⁻¹^2 := by
    rw [← Real.exp_nat_mul, ← exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [he, div_eq_mul_inv, mul_pow]
  linarith only [mul_nonneg (sq_nonneg r) (sq_nonneg (((exp (5*r/18))^3)⁻¹))]

private theorem positive_gap {A B s : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hs : 0 ≤ s) (ht : s ≤ 1) (h : 7089/10000 < A+B) :
    s*(1-s)/2 < (1-s)*A^2+s*B^2 := by
  rcases hs.eq_or_lt with h'|h'
  · subst s
    simpa using sq_pos_of_pos ha
  rcases ht.eq_or_lt with hh|hh
  · subst s
    simpa using sq_pos_of_pos hb
  have hq : 1/2 < (A+B)^2 := by nlinarith
  have hr := mul_lt_mul_of_pos_left hq (mul_pos h' (sub_pos.mpr hh))
  linarith only [hr,sq_nonneg ((1-s)*A-s*B)]

/-- Unit bridge with the two extrapolated line values, measured relative to
the primitive at the bridge start. The hypotheses cover the nominal pairs
and the first regular bridge following a terminal perturbation. -/
theorem unitBridge {r u v s : ℝ} (hr : 0 < r) (hu : 0 < u) (hv : u < v)
    (hm : 2*(385/1000)^2 ≤ u*v) (hd : 5/3 ≤ u+v)
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    (1-s)*value 0 r u v + s*value (-r) (-r) (1/4) (7/4) < exp (-s*r) := by
  let A := 385/1000*exp (5*r/18)
  let B := 467/1000/(exp (5*r/18))^3
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have h := positive_gap hA hB hs ht (barrier (exp_pos (5*r/18)))
  have h1 : r^2*A^2 ≤ exp 0 - value 0 r u v := lower hr hu hv hm hd
  have h2 : r^2*B^2 ≤ exp (-r) - value (-r) (-r) (1/4) (7/4) := upper r
  linarith only [chord hr.le hs ht, mul_lt_mul_of_pos_left h (sq_pos_of_pos hr),
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht), mul_le_mul_of_nonneg_left h2 hs]

/-- Primitive and exterior secant interpolation at arbitrary absolute lags. -/
def primitive (r x : ℝ) := exp (-r*x)/r
def line (f : ℝ → ℝ) (x a b : ℝ) := ((b-x)*f a+(x-a)*f b)/(b-a)
def bridge (f : ℝ → ℝ) (U u v s : ℝ) :=
  (1-s)*line f U (U-v) (U-u)+s*line f (U+1) (U+1+1/4) (U+1+7/4)

private theorem linLeft (r U u v : ℝ) :
    line (primitive r) U (U-v) (U-u) = primitive r U * value 0 r u v := by
  unfold line primitive value
  rw [show -r*(U-v) = -r*U+(0+v*r) by ring, show -r*(U-u) = -r*U+(0+u*r) by ring,
      exp_add, exp_add (-r*U), show U-u-(U-v) = v-u by ring]
  ring

private theorem linRight (r U u v : ℝ) :
    line (primitive r) (U+1) (U+1+u) (U+1+v) =
      primitive r U * value (-r) (-r) u v := by
  unfold line primitive value
  rw [show -r*(U+1+v) = -r*U+(-r+v*(-r)) by ring,
      show -r*(U+1+u) = -r*U+(-r+u*(-r)) by ring,
      exp_add, exp_add (-r*U), show U+1+v-(U+1+u) = v-u by ring]
  ring

/-- A single translated exponential. The incoming long secant has
distances u and v. The outgoing one is the regular long secant. -/
theorem translated {r u v s : ℝ} (U : ℝ) (hr : 0 < r) (hu : 0 < u) (hv : u < v)
    (hm : 2*(385/1000)^2 ≤ u*v) (hd : 5/3 ≤ u+v)
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    bridge (primitive r) U u v s < primitive r (U+s) := by
  have hp : 0 < primitive r U := div_pos (exp_pos _) hr
  have hz : primitive r (U+s) = primitive r U * exp (-s*r) := by
    unfold primitive
    rw [show -r*(U+s) = -r*U + -s*r by ring, exp_add]
    ring
  unfold bridge
  rw [linLeft,linRight,hz]
  linarith only [mul_lt_mul_of_pos_left (unitBridge hr hu hv hm hd hs ht) hp]

variable {ι : Type*}

/-- Combined primitive. Gains need only be positive. -/
def bank (I : Finset ι) (rate gain : ι → ℝ) (x : ℝ) :=
  ∑ i ∈ I, gain i * primitive (rate i) x

private theorem bankLine (I : Finset ι) (rate gain : ι → ℝ) (x a b : ℝ) :
    line (bank I rate gain) x a b =
      ∑ i ∈ I, gain i * line (primitive (rate i)) x a b := by
  unfold line bank
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Strict positivity of the error kernel on the entire bridge, including
both endpoints, for the actual bank of globally translated primitives. -/
theorem bankBridge (I : Finset ι) (rate gain : ι → ℝ) (U : ℝ)
    (hi : I.Nonempty) (hr : ∀ i ∈ I, 0 < rate i) (hg : ∀ i ∈ I, 0 < gain i)
    {u v s : ℝ} (hu : 0 < u) (hv : u < v)
    (hm : 2*(385/1000)^2 ≤ u*v) (hd : 5/3 ≤ u+v)
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    bridge (bank I rate gain) U u v s < bank I rate gain (U+s) := by
  unfold bridge
  rw [bankLine,bankLine,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  unfold bank
  apply Finset.sum_lt_sum_of_nonempty hi
  intro i h
  have hp := mul_lt_mul_of_pos_left (translated U (hr i h) hu hv hm hd hs ht) (hg i h)
  unfold bridge at hp
  linarith only [hp]


/-- Nominal first (U=2) and every regular bridge. -/
theorem nominal (I : Finset ι) (rate gain : ι → ℝ)
    (hi : I.Nonempty) (hr : ∀ i ∈ I, 0 < rate i) (hg : ∀ i ∈ I, 0 < gain i)
    {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ 1) :
    bridge (bank I rate gain) 2 (2-√3) 2 s < bank I rate gain (2+s) ∧
    ∀ U : ℝ, bridge (bank I rate gain) U (1/4) (7/4) s < bank I rate gain (U+s) := by
  have hb : √3 ≤ 7/4 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  constructor
  · apply bankBridge I rate gain 2 hi hr hg _ _ _ _ hs ht
    all_goals nlinarith [Real.sqrt_pos.mpr (show (0:ℝ) < 3 by norm_num)]
  · intro U
    apply bankBridge I rate gain U hi hr hg _ _ _ _ hs ht
    all_goals norm_num

/-- Appendix H, where a and b are the actual incoming long switches bounded
above by those for w=.39. The left distances are 2−b, 2−a. -/
theorem terminal (I : Finset ι) (rate gain : ι → ℝ) (U : ℝ)
    (hi : I.Nonempty) (hr : ∀ i ∈ I, 0 < rate i) (hg : ∀ i ∈ I, 0 < gain i)
    {a b s : ℝ} (hab : a < b) (ha : a ≤ 3/(261/100)-(261/100)/4)
    (hb : b ≤ 3/(261/100)+(261/100)/4)
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    bridge (bank I rate gain) U (2-b) (2-a) s < bank I rate gain (U+s) := by
  have hu : 198/1000 ≤ 2-b := by linarith
  have hv : 1503/1000 ≤ 2-a := by linarith
  apply bankBridge I rate gain U hi hr hg _ _ _ _ hs ht
  · linarith
  · linarith
  · exact le_trans (by norm_num) (mul_le_mul hu hv (by norm_num) (by linarith))
  · linarith

/-- Appendix I, one modified depression. -/
theorem oneContact (I : Finset ι) (rate gain : ι → ℝ) (U : ℝ)
    (hi : I.Nonempty) (hr : ∀ i ∈ I, 0 < rate i) (hg : ∀ i ∈ I, 0 < gain i)
    {a b s : ℝ} (hab : a < b) (ha : a ≤ 3/8) (hb : b ≤ 29/16)
    (hs : 0 ≤ s) (ht : s ≤ 1) :
    bridge (bank I rate gain) U (2-b) (2-a) s < bank I rate gain (U+s) := by
  have hu : 3/16 ≤ 2-b := by linarith
  have hv : 13/8 ≤ 2-a := by linarith
  apply bankBridge I rate gain U hi hr hg _ _ _ _ hs ht
  · linarith
  · linarith
  · exact le_trans (by norm_num) (mul_le_mul hu hv (by norm_num) (by linarith))
  · linarith

#print axioms extrapolation
#print axioms chord
#print axioms barrier
#print axioms unitBridge
#print axioms translated
#print axioms bankBridge
#print axioms nominal
#print axioms terminal
#print axioms oneContact



/- Appendix F. A secant comparison by two derivatives, followed by a positive
spectral shift. No finite-mixture spacing hypothesis is used. -/
private def profile (r o x : ℝ) := exp (o*r*x)/r^2

private theorem profDeriv (r o : ℝ) :
    deriv (profile r o) = fun x => exp (o*r*x)*(o*r)/r^2 := by
  funext x
  have h := ((hasDerivAt_id' x).const_mul (o*r)).exp
  rw [mul_one] at h
  exact (h.div_const (r^2)).deriv

private theorem secDeriv {r o : ℝ} (hr : 0 < r) (ho : o^2=1) (x : ℝ) :
    HasDerivAt (deriv (profile r o)) (exp (o*r*x)) x := by
  rw [profDeriv]
  have h := ((hasDerivAt_id' x).const_mul (o*r)).exp
  rw [mul_one] at h
  convert (h.mul_const (o*r)).div_const (r^2) using 1
  field_simp
  rw [ho]

private theorem profileConvex {r t o : ℝ} (hr : 0 < r) (ht : 0 < t) (ho : o^2=1)
    (h : o*r ≤ o*t) :
    ConvexOn ℝ (Ici (0:ℝ)) (fun x => profile t o x - profile r o x) := by
  have hd : deriv (fun x => profile t o x - profile r o x) =
      fun x => deriv (profile t o) x - deriv (profile r o) x := by
    funext x
    exact deriv_sub (by unfold profile; fun_prop) (by unfold profile; fun_prop)
  apply convexOn_of_deriv2_nonneg' (convex_Ici _)
  · unfold profile
    fun_prop
  · rw [hd]
    intro x _
    exact ((secDeriv ht ho x).sub (secDeriv hr ho x)).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 ≤ deriv (deriv (fun x => profile t o x - profile r o x)) x
    rw [hd]
    change 0 ≤ deriv (deriv (profile t o) - deriv (profile r o)) x
    rw [((secDeriv ht ho x).sub (secDeriv hr ho x)).deriv]
    exact sub_nonneg.mpr (exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hx))

private theorem monotoneDeficit {r t o u v : ℝ} (hr : 0 < r) (ht : 0 < t)
    (ho : o^2=1) (h : o*r ≤ o*t) (hu : 0 ≤ u) (hv : u < v) :
    (value 0 (o*t) u v - 1)/t^2 ≤ (value 0 (o*r) u v - 1)/r^2 := by
  have hp : 0 < v := hu.trans_lt hv
  have hc := (profileConvex hr ht ho h).2 (self_mem_Ici) (show v ∈ Ici (0:ℝ) from hp.le)
    (show 0 ≤ (v-u)/v by exact div_nonneg (by linarith) hp.le)
    (show 0 ≤ u/v by positivity)
    (show (v-u)/v+u/v = 1 by field_simp; ring)
  simp only [smul_eq_mul] at hc
  rw [show (v-u)/v*0+u/v*v = u by field_simp; ring] at hc
  have he : ∀ d : ℝ, 0 < d →
      (v-u)*((value 0 (o*d) u v - 1)/d^2) =
      v*(profile d o u - ((v-u)/v*profile d o 0 + u/v*profile d o v)) := by
    intro d hd
    unfold profile value
    rw [zero_add,zero_add,mul_zero,exp_zero, mul_comm u (o*d),mul_comm v (o*d)]
    have hne : v-u ≠ 0 := (sub_pos.mpr hv).ne'
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hv)
  rw [he t ht,he r hr]
  exact mul_le_mul_of_nonneg_left (by linarith only [hc]) hp.le

def residue (u v a b r : ℝ) := value 0 r u v - value 0 (-r) a b

/-- For one pole the lag comparison, divided by curvature at the evaluation
point, is nonincreasing in the rate, even when the near left knot coincides
with that point. -/
theorem normalized {u v a b r t : ℝ} (hu : 0 ≤ u) (hv : u < v)
    (ha : 0 ≤ a) (hb : a < b) (hr : 0 < r) (hrt : r ≤ t) :
    residue u v a b t/t^2 ≤ residue u v a b r/r^2 := by
  have ht := hr.trans_le hrt
  have h1 := monotoneDeficit hr ht (show (1:ℝ)^2=1 by norm_num)
    (by linarith) hu hv
  have h2 := monotoneDeficit ht hr (show (-1:ℝ)^2=1 by norm_num)
    (by linarith) ha hb
  simp only [one_mul,neg_mul] at h1 h2
  unfold residue
  simp only [sub_div] at h1 h2 ⊢
  linarith only [h1,h2]


/-- Incoming line minus outgoing line, compared at a common location U.
The distances from U to the incoming knots are v and u, and to the
outgoing knots are a and b. -/
def test (f : ℝ → ℝ) (U u v a b : ℝ) :=
  line f U (U-v) (U-u) - line f U (U+a) (U+b)

private theorem testExpansion (I : Finset ι) (rate gain : ι → ℝ) (U u v a b : ℝ) :
    test (bank I rate gain) U u v a b =
      ∑ i ∈ I, gain i * primitive (rate i) U * residue u v a b (rate i) := by
  unfold test
  rw [bankLine,bankLine,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he (r : ℝ) : line (primitive r) U (U+a) (U+b) =
      primitive r U * value 0 (-r) a b := by
    unfold line primitive value
    rw [show -r*(U+b) = -r*U+(0+b*(-r)) by ring,
        show -r*(U+a) = -r*U+(0+a*(-r)) by ring,
        exp_add, exp_add (-r*U), show U+b-(U+a) = b-a by ring]
    ring
  rw [linLeft,he]
  unfold residue
  ring

/-- The shift comparison in the first-contact argument, preserving both
weak and strict positivity. The same factor works for every later location. -/
theorem shift (I : Finset ι) (rate gain : ι → ℝ) (U : ℝ)
    (hi : I.Nonempty) (hr : ∀ i ∈ I, 0 < rate i) (hg : ∀ i ∈ I, 0 < gain i)
    {u v a b : ℝ} (hu : 0 ≤ u) (hv : u < v) (ha : 0 ≤ a) (hb : a < b)
    (htest : 0 ≤ test (bank I rate gain) U u v a b) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℝ, 0 ≤ k →
      exp (-c*k)*test (bank I rate gain) U u v a b ≤
        test (bank I rate gain) (U+k) u v a b := by
  classical
  let A := fun i => residue u v a b (rate i)
  let S := I.filter (fun i => 0 ≤ A i)
  have hS : S.Nonempty := by
    by_contra h
    have hneg : test (bank I rate gain) U u v a b < 0 := by
      rw [testExpansion]
      rw [← Finset.sum_const_zero (s := I)]
      apply Finset.sum_lt_sum_of_nonempty hi
      intro i hI
      have hN : A i < 0 := lt_of_not_ge fun hA =>
        h ⟨i,Finset.mem_filter.mpr ⟨hI,hA⟩⟩
      exact mul_neg_of_pos_of_neg (mul_pos (hg i hI) (div_pos (exp_pos _) (hr i hI))) hN
    exact htest.not_gt hneg
  obtain ⟨j,hj,hmax⟩ := S.exists_max_image rate hS
  obtain ⟨hjI,hjA⟩ := Finset.mem_filter.mp hj
  refine ⟨rate j,hr j hjI,fun k hk => ?_⟩
  rw [testExpansion,testExpansion,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hI
  have hP : 0 < gain i * primitive (rate i) U :=
    mul_pos (hg i hI) (div_pos (exp_pos _) (hr i hI))
  have hmul : primitive (rate i) (U+k) = exp (-rate i*k)*primitive (rate i) U := by
    unfold primitive
    rw [show -rate i*(U+k) = -rate i*k + -rate i*U by ring, exp_add]
    ring
  rw [hmul,show gain i*(exp (-rate i*k)*primitive (rate i) U)*
      residue u v a b (rate i) = exp (-rate i*k)*(gain i*primitive (rate i) U*A i) by
        unfold A; ring]
  by_cases hz : 0 ≤ A i
  · have hle := hmax i (Finset.mem_filter.mpr ⟨hI,hz⟩)
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hle) hk))
      (mul_nonneg hP.le hz)
  · have hlt : rate j < rate i := by
      by_contra! hle
      have hm := normalized hu hv ha hb (hr i hI) hle
      have hdiv : 0 ≤ A i / rate i ^ 2 :=
        le_trans (div_nonneg hjA (sq_nonneg _)) hm
      exact hz (by simpa using (le_div_iff₀ (sq_pos_of_pos (hr i hI))).mp hdiv)
    exact mul_le_mul_of_nonpos_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hlt.le) hk))
      (mul_nonpos_of_nonneg_of_nonpos hP.le (le_of_not_ge hz))

#print axioms normalized
#print axioms shift

private def cap (x : ℝ) := exp x * (x^2-2*x+2) - 2

private theorem capOrder : Monotone cap := by
  apply monotone_of_deriv_nonneg
  · unfold cap; fun_prop
  intro x
  have he : deriv cap x = exp x*x^2 := by
    apply HasDerivAt.deriv
    unfold cap
    have h := hasDerivAt_id' x
    convert (((hasDerivAt_exp x).mul (((h.pow 2).sub (h.const_mul 2)).add_const 2)).sub_const 2) using 1
    simp only [Pi.sub_apply,Pi.pow_apply]
    ring
  rw [he]
  positivity

private def ratio (t x : ℝ) := (exp (t*x)-1)/(t*x)
private def ratioD (t x : ℝ) := (exp (t*x)*(t*x-1)+1)/(t*x^2)

private theorem hdRatio {t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    HasDerivAt (ratio t) (ratioD t x) x := by
  have h := (hasDerivAt_id' x).const_mul t
  have hh := (h.exp.sub_const 1).div h (mul_ne_zero ht hx.ne')
  unfold ratio ratioD
  convert hh using 1
  field_simp
  ring

private theorem hddRatio {t x : ℝ} (ht : t ≠ 0) (hx : 0 < x) :
    HasDerivAt (deriv (ratio t)) (cap (t*x)/(t*x^3)) x := by
  have h := (hasDerivAt_id' x).const_mul t
  have hh := (((h.exp.mul (h.sub_const 1)).add_const 1).div
    (((hasDerivAt_id' x).pow 2).const_mul t) (mul_ne_zero ht (pow_ne_zero 2 hx.ne')))
  have hs : HasDerivAt (ratioD t) (cap (t*x)/(t*x^3)) x := by
    unfold ratioD cap
    convert hh using 1
    simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp
    ring
  apply hs.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (hdRatio ht hy).deriv

private theorem ratioConvex {t : ℝ} (ht : t ≠ 0) :
    ConvexOn ℝ (Ioi (0:ℝ)) (ratio t) := by
  apply convexOn_of_deriv2_nonneg' (convex_Ioi _)
  · intro x hx
    exact (hdRatio ht hx).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (hddRatio ht hx).differentiableAt.differentiableWithinAt
  · intro x hx
    change 0 < x at hx
    change 0 ≤ deriv (deriv (ratio t)) x
    rw [(hddRatio ht hx).deriv]
    have h0 : cap 0 = 0 := by simp [cap]
    rcases lt_or_gt_of_ne ht with ht'|ht'
    · have hz := capOrder (mul_nonpos_of_nonpos_of_nonneg ht'.le hx.le)
      rw [h0] at hz
      exact div_nonneg_of_nonpos hz (mul_nonpos_of_nonpos_of_nonneg ht'.le (by positivity))
    · have hz := capOrder (mul_nonneg ht'.le hx.le)
      rw [h0] at hz
      exact div_nonneg hz (by positivity)

private theorem ratioSlope {t u v : ℝ} (ht : t ≠ 0) (hu : 0 < u) (hv : u < v) :
    (ratio t v - ratio t u)/(v-u) = (1-value 0 t u v)/(t*(u*v)) := by
  have hf := (hu.trans hv).ne'
  have hx := (sub_pos.mpr hv).ne'
  unfold ratio value
  rw [zero_add,zero_add,mul_comm u t,mul_comm v t]
  field_simp
  ring

/-- Coordinatewise knot motion for the normalized second divided difference.
The rate in the denominator automatically reverses the sign of the comparison
for the outgoing knots. -/
theorem distance {t u v a b : ℝ} (ht : t ≠ 0) (hu : 0 < u) (hv : u < v)
    (hab : a < b) (hua : u ≤ a) (hvb : v ≤ b) :
    (1-value 0 t u v)/(t*(u*v)) ≤ (1-value 0 t a b)/(t*(a*b)) := by
  rw [← ratioSlope ht hu hv,← ratioSlope ht (hu.trans_le hua) hab]
  have h1 := (ratioConvex ht).secant_mono (a:=u) (x:=v) (y:=b)
    hu (hu.trans hv) ((hu.trans hv).trans_le hvb)
    hv.ne' (hv.trans_le hvb).ne' hvb
  apply h1.trans
  rcases hua.eq_or_lt with h|h
  · rw [h]
  · exact (ratioConvex ht).secant_mono_aux3 hu ((hu.trans h).trans hab) h hab

private theorem near {t u v a b c : ℝ} (ht : 0 < t) (hu : 0 < u) (hv : u < v)
    (hab : a < b) (hua : u ≤ a) (hvb : v ≤ b)
    (hc : u*v < c*(a*b)) :
    (1-value 0 t u v) < c*(1-value 0 t a b) := by
  have ha := hu.trans_le hua
  have hb := ha.trans hab
  have h := distance ht.ne' hu hv hab hua hvb
  have hpos := extrapolation 0 t ha hab
  rw [exp_zero] at hpos
  have hd : 0 < 1-value 0 t a b := lt_of_lt_of_le (by positivity) hpos
  have hv' := hu.trans hv
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ t*(a*b) by positivity)
  exact lt_of_le_of_lt h (by
    linarith only [mul_lt_mul_of_pos_left hc (show 0 < t*(1-value 0 t a b) by positivity)])

private theorem far {t u v a b c : ℝ} (ht : 0 < t) (hu : 0 < u) (hv : u < v)
    (hab : a < b) (hua : u ≤ a) (hvb : v ≤ b)
    (hc : c*(a*b) < u*v) :
    c*(1-value 0 (-t) a b) < (1-value 0 (-t) u v) := by
  have ha := hu.trans_le hua
  have hb := ha.trans hab
  have h := distance (neg_ne_zero.mpr ht.ne') hu hv hab hua hvb
  have ht' : -t ≠ 0 := neg_ne_zero.mpr ht.ne'
  have hpos := extrapolation 0 (-t) ha hab
  rw [exp_zero] at hpos
  have ht'' : 0 < (-t)^2 := sq_pos_of_ne_zero ht'
  have hd : 0 < 1-value 0 (-t) a b := lt_of_lt_of_le (by positivity) hpos
  have hv' := hu.trans hv
  rw [neg_mul, neg_mul, div_neg, div_neg, neg_le_neg_iff, 
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ t*(a*b) by positivity)
  exact lt_of_lt_of_le (by
    linarith only [mul_lt_mul_of_pos_left hc (show 0 < t*(1-value 0 (-t) a b) by positivity)]) h
#print axioms distance

private theorem nearZero {t u v a b c : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : u < v)
    (hab : a < b) (hua : u ≤ a) (hvb : v ≤ b)
    (hc : u*v < c*(a*b)) :
    (1-value 0 t u v) < c*(1-value 0 t a b) := by
  rcases hu.eq_or_lt with h|h
  · subst u
    have ha : 0 < a := hua.lt_of_ne (by
      intro h
      rw [← h] at hc
      simp at hc)
    have hb := ha.trans hab
    have hc' : 0 < c := pos_of_mul_pos_left (by simpa using hc : 0 < c*(a*b)) (by positivity)
    have hpos := extrapolation 0 t ha hab
    rw [exp_zero] at hpos
    have hd : 0 < 1-value 0 t a b := lt_of_lt_of_le (by positivity) hpos
    have he : value 0 t 0 v = 1 := by simp [value,hv.ne']
    rw [he,sub_self]
    exact mul_pos hc' hd
  · exact near ht h hv hab hua hvb hc

/-- Strict first-contact comparison, valid for a bank of any positive rates and gains.
Both pairs of knots move towards U. Only the two geometric product inequalities
are required, with the same real multiplier c and no sign restriction on the old test. -/
theorem comparison (I : Finset ι) (rate gain : ι → ℝ) (U : ℝ)
    (hi : I.Nonempty) (hr : ∀ i ∈ I, 0 < rate i) (hg : ∀ i ∈ I, 0 < gain i)
    {u v a b p q s w c : ℝ} (hu : 0 ≤ u) (hv : u < v) (ha : 0 < a) (hb : a < b)
    (hpq : p < q) (hsw : s < w) (hup : u ≤ p) (hvq : v ≤ q) (has : a ≤ s) (hbw : b ≤ w)
    (hL : u*v < c*(p*q)) (hR : c*(s*w) < a*b) :
    c*test (bank I rate gain) U p q s w < test (bank I rate gain) U u v a b := by
  rw [testExpansion,testExpansion,Finset.mul_sum]
  apply Finset.sum_lt_sum_of_nonempty hi
  intro i hI
  have hP : 0 < gain i * primitive (rate i) U :=
    mul_pos (hg i hI) (div_pos (exp_pos _) (hr i hI))
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ hP
  unfold residue
  linarith only [nearZero (hr i hI) hu hv hpq hup hvq hL,
    far (hr i hI) ha hb hsw has hbw hR]
#print axioms comparison


private theorem knot (t : ℝ) {u v a b : ℝ} (hu : 0 ≤ u) (hv : u < v)
    (hab : a < b) (hua : u ≤ a) (hvb : v ≤ b) :
    value 0 t a b ≤ value 0 t u v := by
  let f := fun x : ℝ => exp (0+x*t)
  have hf : ConvexOn ℝ univ f := by
    unfold f
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ α β hα hβ h
    have h' := convexOn_exp.2 (mem_univ (x*t)) (mem_univ (y*t)) hα hβ h
    simp only [smul_eq_mul,zero_add] at h' ⊢
    rw [add_mul,mul_assoc,mul_assoc β]
    exact h'
  have h1 := hf.secant_mono (a:=u) (mem_univ u) (mem_univ v) (mem_univ b)
    hv.ne' (hv.trans_le hvb).ne' hvb
  have h2 := hf.secant_mono (a:=b) (mem_univ b) (mem_univ u) (mem_univ a)
    (hv.trans_le hvb).ne hab.ne hua
  have hy : value 0 t u b ≤ value 0 t u v := by
    have e (p : ℝ) (hp : u < p) :
        value 0 t u p = f u - u*((f p-f u)/(p-u)) := by
      have hne := (sub_pos.mpr hp).ne'
      unfold value f
      field_simp
      ring
    rw [e v hv,e b (hv.trans_le hvb)]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left h1 hu) _
  apply le_trans _ hy
  have e (p : ℝ) (hp : p < b) :
      value 0 t p b = f b - b*((f p-f b)/(p-b)) := by
    have hne := (sub_pos.mpr hp).ne'
    unfold value f
    rw [show p-b = -(b-p) by ring]
    field_simp
    ring
  rw [e a hab,e u (hv.trans_le hvb)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left h2
    (hu.trans (hv.trans_le hvb).le)) _

/-- Moving both pairs to the right increases the jump at U. -/
theorem knotOrder (I : Finset ι) (rate gain : ι → ℝ) (U : ℝ)
    (hr : ∀ i ∈ I, 0 < rate i) (hg : ∀ i ∈ I, 0 < gain i)
    {u v a b p q s w : ℝ} (hu : 0 ≤ u) (hv : u < v) (ha : 0 ≤ a) (hb : a < b)
    (hpq : p < q) (hsw : s < w) (hup : u ≤ p) (hvq : v ≤ q) (has : a ≤ s) (hbw : b ≤ w) :
    test (bank I rate gain) U p q a b ≤ test (bank I rate gain) U u v s w := by
  rw [testExpansion,testExpansion]
  apply Finset.sum_le_sum
  intro i hI
  apply mul_le_mul_of_nonneg_left _
    (mul_pos (hg i hI) (div_pos (exp_pos _) (hr i hI))).le
  exact sub_le_sub (knot _ hu hv hpq hup hvq) (knot _ ha hb hsw has hbw)
#print axioms knotOrder


/-- Supremum step in first-contact dominance. Let S contain the positive
later depressions, with reference knots u,v,a,b continuous in the resulting
test at h = sup S. For each d in S, assume the actual pair lies to the right
after a forward shift and its jump is nonpositive. If at h the two product
comparisons hold against the initial reference p,q,s,w, its jump must be
strictly negative. Attainment of h is unnecessary. -/
theorem dominance (I : Finset ι) (rate gain : ι → ℝ) (U : ℝ)
    (hi : I.Nonempty) (hr : ∀ i ∈ I, 0 < rate i) (hg : ∀ i ∈ I, 0 < gain i)
    (S : Set ℝ) (hS : S.Nonempty) (hB : BddAbove S) (h : ℝ) (hh : h = sSup S)
    (u v a b : ℝ → ℝ)
    (hC : ContinuousWithinAt
      (fun d => test (bank I rate gain) U (u d) (v d) (a d) (b d)) S h)
    (later : ∀ d ∈ S, ∃ k x y z r : ℝ, 0 ≤ k ∧ 0 ≤ x ∧ x < y ∧
      x ≤ u d ∧ y ≤ v d ∧ u d < v d ∧ 0 ≤ a d ∧ a d < b d ∧ a d ≤ z ∧
      b d ≤ r ∧ z < r ∧ test (bank I rate gain) (U+k) x y z r ≤ 0)
    {p q s w c : ℝ} (hc : 0 < c) (hu : 0 ≤ u h) (hv : u h < v h)
    (ha : 0 < a h) (hb : a h < b h)
    (hpq : p < q) (hsw : s < w) (hup : u h ≤ p) (hvq : v h ≤ q)
    (has : a h ≤ s) (hbw : b h ≤ w)
    (hL : u h*v h < c*(p*q)) (hR : c*(s*w) < a h*b h) :
    test (bank I rate gain) U p q s w < 0 := by
  have hcl : h ∈ closure S := hh.symm ▸ csSup_mem_closure hS hB
  have hj : test (bank I rate gain) U (u h) (v h) (a h) (b h) ≤ 0 := by
    refine ContinuousWithinAt.closure_le
      (f := fun d => test (bank I rate gain) U (u d) (v d) (a d) (b d)) (g := fun _ => (0:ℝ)) hcl hC
      continuousWithinAt_const ?_
    intro d hd
    obtain ⟨k,x,y,z,r,hk,hx,hy,hxu,hyv,huv,had,hab,haz,hbr,hzr,hJ⟩ := later d hd
    apply le_of_not_gt
    intro hpos
    obtain ⟨t,_,hmove⟩ := shift I rate gain U hi hr hg (hx.trans hxu)
      huv had hab (le_of_lt hpos)
    have hko := knotOrder I rate gain (U+k) hr hg hx hy had hab huv hzr hxu hyv haz hbr
    exact (mul_pos (exp_pos (-t*k)) hpos).not_ge
      ((hmove k hk).trans (hko.trans hJ))
  have hcmp := comparison I rate gain U hi hr hg hu hv ha hb hpq hsw hup hvq has hbw hL hR
  exact neg_of_mul_neg_right (hcmp.trans_le hj) hc.le
#print axioms dominance
end FilterBridge
