import Mathlib.Data.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Uniform forgetting from the symmetric Peano inequalities.

The intervals are indexed by their right endpoints 1 through J.
Index zero is a dummy initial value for the cumulative energies.
In Prefix, x j, y j, a j and b j refer to the gap ending at j+1.
The analytic inputs are supplied explicitly in Prefix. They include the
Peano boundary identity, the long-gap comparison, the extrapolation
bound and the two endpoint relations. No strict sign margin is required.
-/
noncomputable section
namespace Filter72.Energy
set_option maxHeartbeats 800000

/-- Secant evaluated at the right endpoint of a long gap. -/
def sec (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  f a + (2-a)*((f b-f a)/(b-a))

private theorem sec_swap (f : ℝ → ℝ) {a b : ℝ} (h : a ≠ b) :
    sec f a b = sec f b a := by
  unfold sec
  have h' := sub_ne_zero.mpr h
  have h'' := sub_ne_zero.mpr h.symm
  field_simp
  ring

private theorem pivotOrdered {f : ℝ → ℝ} {m a x y : ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 2) f)
    (hg : ConvexOn ℝ (Set.Icc 0 2) (fun z => m*z^2/2-f z))
    (ha : a ∈ Set.Icc (0:ℝ) 2) (hx : x ∈ Set.Icc (0:ℝ) 2)
    (hy : y ∈ Set.Icc (0:ℝ) 2) (hxa : x ≠ a) (hya : y ≠ a) (hxy : x ≤ y) :
    |sec f a y - sec f a x| ≤ (2-a)*(m/2 * |y-x|) := by
  have hs (u : ℝ) (hu : u ≠ a) :
      (m*u^2/2-f u-(m*a^2/2-f a))/(u-a) =
      m/2*(u+a)-(f u-f a)/(u-a) := by
    have h := sub_ne_zero.mpr hu
    field_simp
    ring
  have h1 := hf.secant_mono ha hx hy hxa hya hxy
  have h2 := hg.secant_mono ha hx hy hxa hya hxy
  rw [hs x hxa, hs y hya] at h2
  have hp := sub_nonneg.mpr ha.2
  unfold sec
  have hleft : f a + (2-a)*((f x-f a)/(x-a)) ≤ f a + (2-a)*((f y-f a)/(y-a)) := by
    linarith only [mul_le_mul_of_nonneg_left h1 hp]
  rw [abs_of_nonneg (sub_nonneg.mpr hleft), abs_of_nonneg (sub_nonneg.mpr hxy)]
  linarith only [mul_le_mul_of_nonneg_left h2 hp]

private theorem pivot {f : ℝ → ℝ} {m a x y : ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 2) f)
    (hg : ConvexOn ℝ (Set.Icc 0 2) (fun z => m*z^2/2-f z))
    (ha : a ∈ Set.Icc (0:ℝ) 2) (hx : x ∈ Set.Icc (0:ℝ) 2)
    (hy : y ∈ Set.Icc (0:ℝ) 2) (hxa : x ≠ a) (hya : y ≠ a) :
    |sec f a y - sec f a x| ≤ (2-a)*(m/2 * |y-x|) := by
  rcases le_total x y with h | h
  · exact pivotOrdered hf hg ha hx hy hxa hya h
  · rw [abs_sub_comm, abs_sub_comm y x]
    exact pivotOrdered hf hg ha hy hx hya hxa h

/-- The secant bound used in Prefix follows from the two curvature tests
by moving one knot at a time and averaging the two orders. -/
theorem secantSensitivity {f : ℝ → ℝ} {m a b c d : ℝ}
    (hf : ConvexOn ℝ (Set.Icc 0 2) f)
    (hg : ConvexOn ℝ (Set.Icc 0 2) (fun z => m*z^2/2-f z))
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (57/40:ℝ) 2) (hd : d ∈ Set.Icc (57/40:ℝ) 2) :
    |sec f a b - sec f c d| ≤
      m * (((2-(b+d)/2)*|a-c| + (2-(a+c)/2)*|b-d|)/2) := by
  have ha' : a ∈ Set.Icc (0:ℝ) 2 := ⟨ha.1, by linarith [ha.2]⟩
  have hc' : c ∈ Set.Icc (0:ℝ) 2 := ⟨hc.1, by linarith [hc.2]⟩
  have hb' : b ∈ Set.Icc (0:ℝ) 2 := ⟨by linarith [hb.1], hb.2⟩
  have hd' : d ∈ Set.Icc (0:ℝ) 2 := ⟨by linarith [hd.1], hd.2⟩
  have hab : a ≠ b := ne_of_lt (by linarith [ha.2,hb.1])
  have had : a ≠ d := ne_of_lt (by linarith [ha.2,hd.1])
  have hcb : c ≠ b := ne_of_lt (by linarith [hc.2,hb.1])
  have hcd : c ≠ d := ne_of_lt (by linarith [hc.2,hd.1])
  have h1 := pivot hf hg hb' hc' ha' hcb hab
  have h2 := pivot hf hg hd' hc' ha' hcd had
  rw [sec_swap f hab.symm, sec_swap f hcb.symm] at h1
  rw [sec_swap f had.symm, sec_swap f hcd.symm] at h2
  have h3 := pivot hf hg ha' hd' hb' had.symm hab.symm
  have h4 := pivot hf hg hc' hd' hb' hcd.symm hcb.symm
  linarith only [h1,h2,h3,h4,abs_sub_le (sec f a b) (sec f c b) (sec f c d),
    abs_sub_le (sec f a b) (sec f a d) (sec f c d)]

/-- The two cubic contributions cancel on a mismatch interval of length x.
The first distance product integrates to u*x²/2 - x³/3, the second to
v*x²/2 + x³/3. The same argument applies after reflection. -/
theorem mismatch {m u v x : ℝ} (hm : 0 ≤ m)
    (hu : 79/100 ≤ u) (hv : 79/100 ≤ v) :
    79/100 * m * x^2 ≤
      m * ((u*x^2/2 - x^3/3) + (v*x^2/2 + x^3/3)) := by
  have hp := mul_le_mul_of_nonneg_right (show (79:ℝ)/100 ≤ (u+v)/2 by linarith)
    (mul_nonneg hm (sq_nonneg x))
  linarith only [hp]

/-- Actual integral of the two distance products on a mismatch interval.
The variable r measures distance from the earlier switch. -/
theorem mismatchIntegral {m u v x : ℝ} (hm : 0 ≤ m)
    (hu : 79/100 ≤ u) (hv : 79/100 ≤ v) :
    79/100 * m * x^2 ≤
      ∫ r in (0:ℝ)..x, m * (r*(u-r)+(x-r)*(v+x-r)) := by
  have hd (r : ℝ) :
      HasDerivAt (fun z : ℝ => m*(z^2*(u-v-2*x)/2 + z*(x*(v+x))))
        (m*(r*(u-r)+(x-r)*(v+x-r))) r := by
    have h := hasDerivAt_id' r
    convert (((((h.pow 2).mul_const (u-v-2*x)).div_const 2).add
      (h.mul_const (x*(v+x)))).const_mul m) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  linarith only [mismatch (x := x) hm hu hv]

/-- Integrated mismatch of two actual secants in translated coordinates.
The switches are (0,u) and (x,x+v), with 0 ≤ x ≤ u. Reflection gives
the same comparison for a mismatch at the opposite end. -/
theorem secantLoss {f : ℝ → ℝ} {m u v x : ℝ} (hm : 0 ≤ m)
    (hu : 79/100 ≤ u) (hv : 79/100 ≤ v) (hx : 0 ≤ x) (hxu : x ≤ u)
    (hf : ConvexOn ℝ (Set.Icc 0 (max u (x+v))) (fun z => f z - m*z^2/2)) :
    79/100*m*x^2 ≤ ∫ r in (0:ℝ)..x, 2 *
      (((u-r)*f 0 + r*f u)/u - ((x+v-r)*f x + (r-x)*f (x+v))/v) := by
  have hu' : 0 < u := by linarith
  have hv' : 0 < v := by linarith
  refine (mismatchIntegral (x := x) hm hu hv).trans ?_
  apply intervalIntegral.integral_mono_on_of_le_Ioo hx
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro r hr
  have h1 := hf.secant_mono_aux1
    (show (0:ℝ) ∈ Set.Icc 0 (max u (x+v)) from ⟨le_rfl, hu'.le.trans (le_max_left _ _)⟩)
    (show u ∈ Set.Icc 0 (max u (x+v)) from ⟨hu'.le, le_max_left _ _⟩)
    hr.1 (hr.2.trans_le hxu)
  have h2 := hf.secant_mono_aux1
    (show r ∈ Set.Icc 0 (max u (x+v)) from ⟨hr.1.le, (hr.2.le.trans hxu).trans (le_max_left _ _)⟩)
    (show x+v ∈ Set.Icc 0 (max u (x+v)) from ⟨by positivity, le_max_right _ _⟩)
    hr.2 (show x < x+v by linarith)
  have h3 : f r + m*r*(u-r)/2 ≤ ((u-r)*f 0 + r*f u)/u := by
    apply (le_div_iff₀ hu').mpr
    linarith only [h1]
  have h4 : ((x+v-r)*f x + (r-x)*f (x+v))/v ≤ f r - m*(x-r)*(v+x-r)/2 := by
    apply (div_le_iff₀ hv').mpr
    linarith only [h2]
  linarith only [h3,h4]

/-- Difference coordinates x and y, midpoint coordinates a and b. -/
theorem endpointSquares {a b x y : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 57/40 ≤ b) (hb' : b ≤ 2) :
    (-a*x + b*y)^2 ≤ 5*(x^2+y^2) ∧
    (((2-b)*|x| + (2-a)*|y|)/2)^2 ≤ (21/20)^2*(x^2+y^2) := by
  have hn := add_nonneg (sq_nonneg x) (sq_nonneg y)
  constructor
  · have hc : a^2 + b^2 ≤ 5 := by
      nlinarith [mul_nonneg ha (sub_nonneg.mpr ha'),
        mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hb')]
    linarith only [mul_le_mul_of_nonneg_right hc hn, sq_nonneg (b*x+a*y)]
  · have hc : (2-b)^2 + (2-a)^2 ≤ 4*(21/20)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hb),
        mul_nonneg (sub_nonneg.mpr ha') ha]
    have hp := mul_le_mul_of_nonneg_right hc hn
    rw [← sq_abs x, ← sq_abs y] at hp ⊢
    linarith only [hp, sq_nonneg ((2-a)*|x| - (2-b)*|y|)]

/-- Two different quadratic inequalities are used. The first propagates
the state estimate. The second is sharper near S = 8 q². -/
theorem stateSquares {d v s r : ℝ} (hd : d^2 ≤ 20/3*s) (hv : v^2 ≤ 5*r) :
    (-d/2 + v)^2 ≤ 20/3*(s+r) ∧
    (-d/2 + v)^2 ≤ 25/9*s + 25/2*r := by
  constructor
  · linarith only [hd, hv, sq_nonneg (3*d + 2*v)]
  · linarith only [hd, hv, sq_nonneg (d + 3*v)]

/-- A division-free contraction test, valid also when r vanishes. -/
theorem contract {s r t k m e : ℝ} (hm : 0 < m) (hr : 0 ≤ r)
    (ht : t^2 ≤ 25/9*s+25/2*r)
    (hk : k^2 ≤ m^2 * ((21/20)^2*r))
    (hlo : 79/100*m*s ≤ e) (hid : e = -k*t) : s ≤ 8*r := by
  by_contra! h
  have hs : 0 < s := lt_of_le_of_lt (by positivity) h
  have h1 := mul_self_le_mul_self (show 0 ≤ 79/100*m*s by positivity) hlo
  rw [hid] at h1
  have h2 : (79/100*s)^2 ≤ (21/20)^2*r*t^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    linarith only [h1, mul_le_mul_of_nonneg_right hk (sq_nonneg t)]
  have h3 := mul_le_mul_of_nonneg_right ht hr
  have h4 := mul_lt_mul_of_pos_right h hs
  have h5 := mul_le_mul_of_nonneg_right h.le hr
  linarith only [h2,h3,h4,h5,sq_nonneg r]

/-- Data of a pair of calibrated prefixes. Here x,y are the two knot
differences and a,b the midpoints. d denotes a difference of positive
parts, t a signed state difference, and k a residual difference. -/
structure Prefix (J : ℕ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  x : ℕ → ℝ
  y : ℕ → ℝ
  d : ℕ → ℝ
  t : ℕ → ℝ
  k : ℕ → ℝ
  m : ℕ → ℝ
  e : ℕ → ℝ
  s : ℕ → ℝ
  start : s 0 = 0 ∧ t 0 = 0 ∧ e 0 = 0
  curvature : ∀ j, j ≤ J → 0 < m j
  decreasing : ∀ j, j < J → m (j+1) ≤ m j
  rows : ∀ j, j < J → 0 ≤ a j ∧ a j ≤ 1 ∧ 57/40 ≤ b j ∧ b j ≤ 2 ∧
    |x j| ≤ 1 ∧ |y j| ≤ 23/40
  sum : ∀ j, j < J → s (j+1) = s j + ((x j)^2+(y j)^2)
  contact : ∀ j, j < J → (d j)^2 ≤ (t j)^2
  slope : ∀ j, j < J → t (j+1) = -d j/2 + (-a j*x j + b j*y j)
  secant : ∀ j, j < J → |k (j+1)| ≤ m j *
    (((2-b j)*|x j| + (2-a j)*|y j|)/2)
  lower : ∀ j, j < J → 79/100*m (j+1)*((x j)^2+(y j)^2) ≤ e (j+1) - e j
  boundary : ∀ j, j < J → e (j+1) = -k (j+1)*t (j+1)

variable {J : ℕ} (p : Prefix J)

/-- Accumulate the long-gap inequalities, using decreasing curvature. -/
theorem growth (j : ℕ) (hj : j ≤ J) :
    0 ≤ p.s j ∧ (p.t j)^2 ≤ 20/3*p.s j ∧
    79/100*p.m j*p.s j ≤ p.e j := by
  induction j with
  | zero => simp [p.start.1,p.start.2.1,p.start.2.2]
  | succ j ih =>
    obtain ⟨hs,ht,he⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨ha,ha',hb,hb',_,_⟩ := p.rows j hj
    have hv := (endpointSquares (x := p.x j) (y := p.y j) ha ha' hb hb').1
    rw [p.sum j hj, p.slope j hj]
    refine ⟨add_nonneg hs (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      (stateSquares ((p.contact j hj).trans ht) hv).1, ?_⟩
    linarith only [he, p.lower j hj, mul_le_mul_of_nonneg_right (p.decreasing j hj) hs]

/-- Each step controls the sum of *all* earlier squared displacements. -/
theorem step (j : ℕ) (hj : j < J) :
    p.s j ≤ 8*((p.x j)^2+(p.y j)^2) := by
  obtain ⟨_,ht,he⟩ := growth p j hj.le
  obtain ⟨ha,ha',hb,hb',_,_⟩ := p.rows j hj
  obtain ⟨hv,hw⟩ := endpointSquares (x := p.x j) (y := p.y j) ha ha' hb hb'
  have ht' := (stateSquares ((p.contact j hj).trans ht) hv).2
  rw [← p.slope j hj] at ht'
  have hk := mul_self_le_mul_self (abs_nonneg _) (p.secant j hj)
  rw [← sq, sq_abs, ← sq, mul_pow] at hk
  have he' : 79/100*p.m j*p.s j ≤ p.e (j+1) := by
    linarith only [he, p.lower j hj, mul_nonneg (p.curvature (j+1) hj).le
      (add_nonneg (sq_nonneg (p.x j)) (sq_nonneg (p.y j)))]
  exact contract (p.curvature j hj.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    ht' (hk.trans (mul_le_mul_of_nonneg_left hw (sq_nonneg _))) he' (p.boundary j hj)

/-- Iterate backwards over any interval, without inverting the ratio. -/
theorem decay (i n : ℕ) (hn : i+n ≤ J) :
    p.s i ≤ (8/9)^n * p.s (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : p.s (i+n) ≤ 8/9 * p.s (i+n+1) := by
      rw [p.sum (i+n) hn]
      linarith only [step p (i+n) hn]
    refine (ih (Nat.le_of_succ_le hn)).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

private theorem terminal (j : ℕ) (hj : j ≤ J) : 20/3 * p.s j ≤ 81 := by
  cases j with
  | zero => simp [p.start.1]
  | succ j =>
    obtain ⟨_,_,_,_,hx,hy⟩ := p.rows j hj
    have h1 := mul_self_le_mul_self (abs_nonneg _) hx
    have h2 := mul_self_le_mul_self (abs_nonneg _) hy
    rw [← sq, sq_abs] at h1 h2
    rw [p.sum j hj]
    linarith only [step p j hj, h1, h2]

/-- Uniform squared state bound, including a zero-length buffer. -/
theorem forgettingSquared (i : ℕ) (hi : i ≤ J) :
    (p.t i)^2 ≤ 81 * (8/9)^(J-i) := by
  have h := decay p i (J-i) (by rw [Nat.add_sub_of_le hi])
  rw [Nat.add_sub_of_le hi] at h
  have h' := mul_le_mul_of_nonneg_left (terminal p J le_rfl)
    (show 0 ≤ (8/9:ℝ)^(J-i) by positivity)
  linarith only [(growth p i hi).2.1, h, h']

/-- Terminal forgetting with constants independent of the curvature profile. -/
theorem forgetting (i : ℕ) (hi : i ≤ J) :
    |p.t i| ≤ 9 * Real.sqrt ((8/9)^(J-i)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [forgettingSquared p i hi]

/-- One-sided node contacts are nonexpansive at the plateau. -/
theorem contactSquares (x y : ℝ) : (max x 0 - max y 0)^2 ≤ (x-y)^2 := by
  rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
  · rw [max_eq_right hx, max_eq_right hy]
    linarith only [sq_nonneg (x-y)]
  · rw [max_eq_right hx, max_eq_left hy]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx hy]
  · rw [max_eq_left hx, max_eq_right hy]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hy]
  · rw [max_eq_left hx, max_eq_left hy]

/-- Endpoint slope differences after integrating each long gap from the
right, including the first case with a=c=0 and e=f=0. -/
theorem slopeDifference (a b c d e f : ℝ) :
    (-1/2 - (e/2 + 1 - (b^2-a^2)/2)) - (-1/2 - (f/2 + 1 - (d^2-c^2)/2)) =
      -(e-f)/2 + (-(a+c)/2*(a-c) + (b+d)/2*(b-d)) := by
  ring

/-- A buffer of twelve rows per requested binary digit plus 48 rows suffices
for the terminal contribution to the absolute state error. -/
theorem buffer (i bits : ℕ) (h : i + 12*(bits+4) ≤ J) :
    |p.t i| ≤ (1/2:ℝ)^bits := by
  have hi := (Nat.le_add_right i (12*(bits+4))).trans h
  have h1 : 12*(bits+4) ≤ J-i := Nat.le_sub_of_add_le (by rw [Nat.add_comm]; exact h)
  have h2 := pow_le_pow_of_le_one (show (0:ℝ) ≤ 8/9 by norm_num)
    (show (8:ℝ)/9 ≤ 1 by norm_num) h1
  rw [pow_mul] at h2
  have h3 := pow_le_pow_left₀ (show (0:ℝ) ≤ (8/9)^12 by norm_num)
    (show (8/9:ℝ)^12 ≤ 1/4 by norm_num) (bits+4)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (show (0:ℝ) ≤ 81 by norm_num)
  rw [pow_add] at h4
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, ← pow_mul, Nat.mul_comm, pow_mul, show (1/2:ℝ)^2 = 1/4 by norm_num]
  linarith only [h4,forgettingSquared p i hi,show (0:ℝ) ≤ (1/4)^bits by positivity]

#print axioms contactSquares
#print axioms slopeDifference
#print axioms buffer
#print axioms secantSensitivity
#print axioms mismatch
#print axioms mismatchIntegral
#print axioms secantLoss
#print axioms endpointSquares
#print axioms stateSquares
#print axioms contract
#print axioms growth
#print axioms step
#print axioms decay
#print axioms forgettingSquared
#print axioms forgetting
end Filter72.Energy
