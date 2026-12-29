import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Filter133.Tangent

open Filter Topology
noncomputable section

-- The critical orbit enters only through positive rows, their growth,
-- the initial bound and the differentiated-chart error.
def eta (j : ℝ) : ℝ := (3 / 10^17) * (36/j)^20
def site (n : ℕ) : ℝ := (n : ℝ) + 2454
def mass (A p : ℕ → ℝ) (n : ℕ) : ℝ := A n * (p n - site n * eta (site n))
def upper (j a : ℝ) : ℝ := (j+8)*a*eta j
def lower (j a : ℝ) : ℝ := (j-8)*a*eta j

theorem site_bound (n : ℕ) : 2454 ≤ site n := by
  unfold site
  have : 0 ≤ (n : ℝ) := by positivity
  linarith

theorem site_succ (n : ℕ) : site (n+1) = site n + 1 := by
  unfold site
  push_cast
  ring

theorem eta_pos {j : ℝ} (hj : 0 < j) : 0 < eta j := by
  unfold eta
  positivity

theorem eta_step {j : ℝ} (hj : 0 < j) : (j+20)*eta (j+1) ≤ j*eta j := by
  have h : 1+(20:ℝ)*(1/j) ≤ (1+1/j)^20 := by
    have h0 : (-2:ℝ) ≤ 1/j := by
      have : 0 < 1/j := by positivity
      linarith
    simpa using one_add_mul_le_pow h0 20
  have he := mul_le_mul_of_nonneg_right h (le_of_lt (eta_pos (show 0 < j+1 by linarith)))
  have h1 : (1+1/j)^20 * eta (j+1) = eta j := by
    unfold eta
    rw [← mul_left_comm, ← mul_pow]
    have heq : (1+1/j)*(36/(j+1)) = 36/j := by field_simp
    rw [heq]
  rw [h1] at he
  calc
    _ = j*((1+20*(1/j))*eta (j+1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left he hj.le

theorem deficit_bounds {j a p : ℝ} (ha : 0 < a) (hp : |p - 1/a| < 8*eta j) :
    lower j a < 1-a*(p-j*eta j) ∧ 1-a*(p-j*eta j) < upper j a := by
  obtain ⟨lo, hi⟩ := abs_lt.mp hp
  have eq : a*(1/a) = 1 := by field_simp
  unfold lower upper
  constructor
  · linarith only [mul_lt_mul_of_pos_left hi ha, eq]
  · linarith only [mul_lt_mul_of_pos_left lo ha, eq]

theorem separated {j a b : ℝ} (hj : 2454 ≤ j) (ha : 0 < a)
    (hb : j*b ≤ (j+2)*a) : upper (j+1) b < lower j a := by
  have hj0 : 0 < j := by linarith
  have hj8 : 0 < j-8 := by linarith
  have he := eta_pos (show 0 < j+1 by linarith)
  have hs : (j+9)*(j+2) < (j-8)*(j+20) := by nlinarith
  unfold upper lower
  apply lt_of_mul_lt_mul_left _ hj0.le
  calc
    _ = (j+9)*(j*b)*eta (j+1) := by ring
    _ ≤ (j+9)*((j+2)*a)*eta (j+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by linarith)) he.le
    _ = (j+9)*(j+2)*(a*eta (j+1)) := by ring
    _ < (j-8)*(j+20)*(a*eta (j+1)) :=
      mul_lt_mul_of_pos_right hs (mul_pos ha he)
    _ = ((j-8)*a)*((j+20)*eta (j+1)) := by ring
    _ ≤ ((j-8)*a)*(j*eta j) :=
      mul_le_mul_of_nonneg_left (eta_step hj0) (mul_pos hj8 ha).le
    _ = _ := by ring

theorem upper_step {j a b : ℝ} (hj : 2454 ≤ j) (ha : 0 < a)
    (hb : j*b ≤ (j+2)*a) : (j+1)*upper (j+1) b ≤ j*upper j a := by
  have hj0 : 0 < j := by linarith
  apply le_trans (mul_le_mul_of_nonneg_left (separated hj ha hb).le
    (show 0 ≤ j+1 by linarith))
  have h : (j+1)*(j-8) ≤ j*(j+8) := by nlinarith
  unfold lower upper
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right h (mul_pos ha (eta_pos hj0)).le

theorem initial_bound {a : ℝ} (h : a ≤ 7/10*50*2454) :
    upper 2454 a < 2/10^45 := by
  calc
    _ ≤ upper 2454 (7/10*50*2454) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num))
        (eta_pos (by norm_num)).le
    _ < _ := by norm_num [upper, eta]

#print axioms site_bound
#print axioms site_succ
#print axioms eta_pos
#print axioms eta_step
#print axioms deficit_bounds
#print axioms separated
#print axioms upper_step
#print axioms initial_bound

-- This includes the limit, the sign of the denominator and the first-site constant.
theorem concentration (A p : ℕ → ℝ)
    (ha : ∀ n, 0 < A n)
    (hf : A 0 ≤ 7/10*50*2454)
    (hg : ∀ n, A (n+1) ≤ (1+2/site n)*A n)
    (hp : ∀ n, |p n - 1/A n| < 8*eta (site n)) :
    StrictMono (mass A p) ∧ Tendsto (mass A p) atTop (𝓝 1) ∧
    1 - mass A p 0 < 2 / 10^45 ∧
    ∀ n, 0 < p n - site n * eta (site n) ∧ mass A p n < 1 := by
  have hpos (n : ℕ) : 0 < site n := by linarith [site_bound n]
  have hg' (n : ℕ) : site n * A (n+1) ≤ (site n + 2)*A n := by
    apply le_trans (mul_le_mul_of_nonneg_left (hg n) (hpos n).le)
    have h := hpos n
    apply le_of_eq
    field_simp
  have hd (n : ℕ) : lower (site n) (A n) < 1 - mass A p n ∧
      1 - mass A p n < upper (site n) (A n) :=
    deficit_bounds (ha n) (hp n)
  have hsmall (n : ℕ) : mass A p n < 1 := by
    have hl : 0 < lower (site n) (A n) :=
      mul_pos (mul_pos (by linarith [site_bound n]) (ha n)) (eta_pos (hpos n))
    linarith only [hl,(hd n).1]
  have hmono : StrictMono (mass A p) := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hs : upper (site (n+1)) (A (n+1)) < lower (site n) (A n) := by
      rw [site_succ]
      exact separated (site_bound n) (ha n) (hg' n)
    linarith only [(hd (n+1)).2,hs,(hd n).1]
  have hinit : 1 - mass A p 0 < 2 / 10^45 := by
    apply lt_trans (hd 0).2
    simpa [site] using initial_bound hf
  have hdec : Antitone (fun n => site n * upper (site n) (A n)) := by
    apply antitone_nat_of_succ_le
    intro n
    rw [site_succ]
    exact upper_step (site_bound n) (ha n) (hg' n)
  have hlim : Tendsto site atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R:=ℝ))
    intro n
    unfold site
    linarith
  have hlim' : Tendsto (fun n => 1 - mass A p n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x:=site 0 * upper (site 0) (A 0))).div_atTop hlim)
    · intro n
      exact sub_nonneg.mpr (hsmall n).le
    · intro n
      apply le_trans (hd n).2.le
      apply (le_div_iff₀ (hpos n)).mpr
      rw [mul_comm]
      exact hdec (Nat.zero_le n)
  refine ⟨hmono, ?_, hinit, ?_⟩
  · simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hlim'
  · intro n
    have hm : 0 < mass A p n := by
      have hzero : (2:ℝ) / 10^45 < 1 := by norm_num
      linarith only [hinit, hmono.monotone (Nat.zero_le n), hzero]
    exact ⟨pos_of_mul_pos_right hm (ha n).le,hsmall n⟩

theorem budget {energy w : ℝ} (hw : w ≤ 2/10^45)
    (h : energy ≤ 49/100 + w*10^42) : energy < 4095/8192 := by
  linarith

#print axioms concentration
#print axioms budget

-- A moving window starts in a fresh sequence at site i.
theorem eta_ratio {i : ℝ} (hi : 2450 ≤ i) :
    eta i ≤ 1009/1000 * eta (i+1) := by
  have hi0 : 0 < i := by linarith
  have hr : 1 + 1/i ≤ 2451/2450 := by
    have hd : 1/i ≤ 1/2450 := by rw [div_le_div_iff₀ hi0 (by norm_num)]; linarith
    linarith only [hd]
  have hr' : (1 + 1/i)^20 ≤ (1009:ℝ)/1000 := by
    exact le_trans (pow_le_pow_left₀ (by positivity) hr 20) (by norm_num)
  have he : (1+1/i)^20 * eta (i+1) = eta i := by
    unfold eta
    rw [← mul_left_comm, ← mul_pow]
    have heq : (1+1/i)*(36/(i+1)) = 36/i := by field_simp
    rw [heq]
  rw [← he]
  exact mul_le_mul_of_nonneg_right hr' (eta_pos (by linarith)).le

def startingError (w : ℕ) : ℝ := (16/1000) * (24/1000)^w

theorem window_exists (n : ℕ) :
    ∃ w : ℕ, w ≤ n+32 ∧ startingError w ≤ eta ((n : ℝ)+2482) := by
  refine ⟨n+32,le_rfl,?_⟩
  induction n with
  | zero => norm_num [startingError,eta]
  | succ n ih =>
    have h : 2450 ≤ (n:ℝ)+2482 := by
      have : 0 ≤ (n:ℝ) := by positivity
      linarith
    rw [show n.succ+32 = n+32+1 by omega, Nat.cast_succ]
    have he : (n:ℝ)+1+2482 = (n:ℝ)+2482+1 := by ring
    rw [he]
    have hp := eta_pos (show 0 < (n:ℝ)+2482+1 by linarith)
    have hh : startingError (n+32+1) = (24/1000)*startingError (n+32) := by
      unfold startingError
      rw [pow_succ]
      ring
    rw [hh]
    linarith only [eta_ratio h,ih,hp]

theorem window_error {i : ℝ} (hi : 2450 ≤ i) (e : ℕ → ℝ) (w : ℕ)
    (h0 : e 0 ≤ 16/1000)
    (hs : ∀ t < w, e (t+1) ≤ (24/1000)*e t + 62*eta (i+(t : ℝ)))
    (hw : startingError w ≤ eta (i+(w : ℝ))) :
    e w ≤ 71*eta (i+(w : ℝ)) := by
  have bound (k : ℕ) (hk : k ≤ w) : e k ≤ startingError k + 70*eta (i+(k : ℝ)) := by
    induction k with
    | zero =>
      have h := eta_pos (show 0 < i by linarith)
      simp only [startingError,pow_zero,mul_one,Nat.cast_zero,add_zero]
      linarith
    | succ k ih =>
      have ht : 2450 ≤ i+(k:ℝ) := by
        have : 0 ≤ (k:ℝ) := by positivity
        linarith
      have he := eta_ratio ht
      have hp := eta_pos (show 0 < i+(k:ℝ)+1 by linarith)
      have hh : startingError k.succ = (24/1000)*startingError k := by
        unfold startingError
        rw [pow_succ]
        ring
      rw [Nat.cast_succ, ← add_assoc i, hh]
      linarith only [he,hp,hs k hk,ih (Nat.le_of_succ_le hk)]
  linarith only [bound w le_rfl, hw]

#print axioms eta_ratio
#print axioms window_exists
#print axioms window_error

-- The direct discrete majorant is a telescoping potential. It also gives
-- convergence for every nonnegative site error below the sharpened bound.
def reservoir (x : ℝ) : ℝ := 5/16*x^4*eta x

theorem reservoir_initial : reservoir 2481 < 61/10^42 := by
  norm_num [reservoir,eta]

theorem reservoir_step {x : ℝ} (hx : 0 < x) :
    5*(x+1)^3*eta (x+1) ≤ reservoir x - reservoir (x+1) := by
  have hx1 : 0 < x+1 := by positivity
  have h : 1+16*(1/(x+1)) ≤ (1+1/x)^16 := by
    have hm : 1/(x+1) ≤ 1/x := by
      exact one_div_le_one_div_of_le hx (by linarith)
    have H : (-2:ℝ) ≤ 1/x := by
      have : 0 < 1/x := by positivity
      linarith
    have hp : 1+(16:ℝ)*(1/x) ≤ (1+1/x)^16 := by simpa using one_add_mul_le_pow H 16
    linarith only [hm,hp]
  have he := mul_le_mul_of_nonneg_right h (show 0 ≤ reservoir (x+1) by
    unfold reservoir
    exact mul_nonneg (by positivity) (eta_pos hx1).le)
  have ha : (1+1/x)^16 * reservoir (x+1) = reservoir x := by
    unfold reservoir eta
    field_simp
  have hb : 16*(1/(x+1))*reservoir (x+1) = 5*(x+1)^3*eta (x+1) := by
    unfold reservoir
    field_simp
  rw [ha,add_mul,one_mul,hb] at he
  linarith only [he]

theorem total_row_bound (f : ℕ → ℝ) (hpos : ∀ n, 0 ≤ f n)
    (h : ∀ n, f n ≤ 5*((n:ℝ)+2482)^3*eta ((n:ℝ)+2482)) :
    Summable f ∧ ∑' n, f n < 61/10^42 := by
  have ht (n : ℕ) : (∑ i ∈ Finset.range n, f i) + reservoir ((n:ℝ)+2481)
      ≤ reservoir 2481 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : 0 ≤ (n:ℝ) := by positivity
      have hr := reservoir_step (show 0 < (n:ℝ)+2481 by linarith)
      rw [show (n:ℝ)+2481+1=(n:ℝ)+2482 by ring] at hr
      rw [Finset.sum_range_succ,Nat.cast_succ,show (n:ℝ)+1+2481=(n:ℝ)+2482 by ring]
      linarith only [h n,ih,hr]
  have hs (n : ℕ) : (∑ i ∈ Finset.range n, f i) ≤ reservoir 2481 := by
    have hp : 0 < (n:ℝ)+2481 := by positivity
    have hres : 0 ≤ reservoir ((n:ℝ)+2481) :=
      mul_nonneg (by positivity) (eta_pos hp).le
    linarith only [ht n,hres]
  exact ⟨summable_of_sum_range_le hpos hs,
    lt_of_le_of_lt (Real.tsum_le_of_sum_range_le hpos hs) reservoir_initial⟩

theorem eta_site_small {j : ℝ} (hj : 2482 ≤ j) : j^3*eta j < 1/1000 := by
  have hj0 : 0 < j := by linarith
  have he : j^3 * eta j = 3/10^17 * 36^20 * (1/j)^17 := by
    unfold eta
    field_simp
  rw [he]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by norm_num) hj) 17)
      (by positivity)) (by norm_num)

#print axioms reservoir_initial
#print axioms reservoir_step
#print axioms total_row_bound
#print axioms eta_site_small

theorem window_row {j g a p b u : ℝ}
    (hj : 2482 ≤ j) (hg : 0 < g) (hsq : g^2 = j^3)
    (ha : 0 < a) (hA : a ≤ 7/10*g) (hp : |p-1/a| < 8*eta j)
    (hu : |u| ≤ 16/1000) (hb : |b-u| ≤ 71*eta j) :
    0 < p ∧ |a-1/p| + |a*b-u/p| < 5*j^3*eta j := by
  have hj0 : 0 < j := by linarith
  have he := eta_pos hj0
  have hg' : 1000 < g := by
    have hc : (2482:ℝ)^3 ≤ j^3 := pow_le_pow_left₀ (by norm_num) hj 3
    nlinarith only [hc,hsq,hg]
  have hsmall : 8*a*eta j < 1/100 := by
    have hs := eta_site_small hj
    rw [← hsq] at hs
    have h1 : 8*a ≤ 10*g^2 := by nlinarith only [hg',hA]
    linarith only [hs,mul_le_mul_of_nonneg_right h1 he.le]
  have hunit : |a*p-1| < 8*a*eta j := by
    have hcancel : a*p-1 = a*(p-1/a) := by field_simp
    rw [hcancel, abs_mul, abs_of_pos ha]
    linarith only [mul_lt_mul_of_pos_left hp ha]
  have hap : 99/100 < a*p := by linarith only [(abs_lt.mp hunit).1,hsmall]
  have hpp : 0 < p := pos_of_mul_pos_right (show 0 < a*p by linarith only [hap]) ha.le
  have hpinv : 1/p ≤ 71/100*g := by
    rw [div_le_iff₀ hpp]
    linarith only [hap, mul_le_mul_of_nonneg_right hA hpp.le]
  have hcoef : |a-1/p| ≤ 4*g^2*eta j := by
    have hh : a - 1/p = (a*p-1)*(1/p) := by field_simp
    rw [hh,abs_mul,abs_of_pos (show 0 < 1/p by positivity)]
    calc
      _ ≤ (8*a*eta j)*(71/100*g) :=
        mul_le_mul hunit.le hpinv (by positivity) (by positivity)
      _ ≤ (8*(7/10*g)*eta j)*(71/100*g) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hA (by norm_num)) he.le) (by positivity)
      _ ≤ _ := by linarith only [show 0 ≤ g^2*eta j by positivity]
  have hfast : |a*b-u/p| ≤ 1/10*g^2*eta j + 16/1000*(4*g^2*eta j) := by
    have hh : a*b-u/p = a*(b-u)+u*(a-1/p) := by ring
    have h1 : a*71 ≤ 1/10*g^2 := by nlinarith only [hg',hA]
    rw [hh]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_of_pos ha,abs_mul]
    refine add_le_add ?_ (mul_le_mul hu hcoef (abs_nonneg _) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hb ha.le,mul_le_mul_of_nonneg_right h1 he.le]
  rw [← hsq]
  exact ⟨hpp, by linarith only [hcoef,hfast,show 0 < g^2*eta j by positivity]⟩

#print axioms window_row

-- T=(a b; c d), U=(A B; C D), with the first components as denominators.
def project (a b c d z : ℝ) : ℝ := (b+z*d)/(a+z*c)

theorem projection_cone {a b c d z : ℝ}
    (ha : 1 ≤ a) (hb : |b| ≤ (722/1000)/2450) (hc : |c| ≤ 35/10000)
    (hd : |d| ≤ 23/1000) (hz : |z| ≤ 16/1000) :
    99994/100000 < a+z*c ∧ |project a b c d z| < 67/100000 := by
  have hc' : |z*c| ≤ (16/1000)*(35/10000) := by
    rw [abs_mul]
    exact mul_le_mul hz hc (abs_nonneg _) (by norm_num)
  have hd' : |z*d| ≤ (16/1000)*(23/1000) := by
    rw [abs_mul]
    exact mul_le_mul hz hd (abs_nonneg _) (by norm_num)
  have hh : 99994/100000 < a+z*c := by linarith only [(abs_le.mp hc').1,ha]
  refine ⟨hh,?_⟩
  have hp : 0 < a+z*c := by linarith only [hh]
  unfold project
  rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  linarith only [abs_add_le b (z*d),hh,hb,hd']

theorem project_identity {a b c d z A B C D u : ℝ}
    (hx : a+z*c ≠ 0) (hy : A+u*C ≠ 0) :
    (a+z*c)*(project a b c d z - project A B C D u) =
       (z-u)*(d-c*project A B C D u) +
       ((b-B)-(a-A)*project A B C D u) + u*((d-D)-(c-C)*project A B C D u) := by
  unfold project
  field_simp
  ring

theorem project_step {a b c d z A B C D u e : ℝ}
    (hx : 99994/100000 < a+z*c) (hy : 0 < A+u*C)
    (hc : |c| ≤ 35/10000) (hd : |d| ≤ 23/1000)
    (hu : |u| ≤ 16/1000) (hp : |project A B C D u| ≤ 16/1000)
    (hr : |a-A|+|b-B| ≤ 31*e) (hs : |c-C|+|d-D| ≤ 31*e) :
    |project a b c d z - project A B C D u| ≤ 24/1000*|z-u| + 62*e := by
  let y := project A B C D u
  have he : 0 ≤ e := by linarith only [hr,abs_nonneg (a-A),abs_nonneg (b-B)]
  have hv : 0 < a+z*c := by linarith only [hx]
  have hp' : |y| ≤ 16/1000 := hp
  have hsub (s t : ℝ) : |s-t*y| ≤ |s|+|t| * (16/1000) := by
    apply le_trans (abs_sub _ _)
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hp' (abs_nonneg t))
  have h1 : |(z-u)*(d-c*y)| ≤ |z-u| * (23/1000+(35/10000)*(16/1000)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by linarith only [hsub d c,hc,hd]) (abs_nonneg _)
  have h2 : |(b-B)-(a-A)*y| ≤ 31*e := by
    linarith only [hsub (b-B) (a-A),hr,abs_nonneg (a-A)]
  have h3 : |u*((d-D)-(c-C)*y)| ≤ 16/1000*(31*e) := by
    rw [abs_mul]
    exact mul_le_mul hu (by linarith only [hsub (d-D) (c-C),hs,abs_nonneg (c-C)])
      (abs_nonneg _) (by norm_num)
  let M := 24/1000 * |z-u| + 62*e
  apply le_of_mul_le_mul_left _ hv
  rw [← abs_of_pos hv, ← abs_mul,project_identity hv.ne' hy.ne',abs_of_pos hv]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  have h4 := mul_le_mul_of_nonneg_right hx.le (show 0 ≤ M by unfold M; positivity)
  change |(z-u)*(d-c*y)| + |(b-B)-(a-A)*y| + |u*((d-D)-(c-C)*y)| ≤ (a+z*c)*M
  unfold M at h4 ⊢
  linarith only [h1,h2,h3,h4,abs_nonneg (z-u),he]

#print axioms projection_cone
#print axioms project_identity
#print axioms project_step

-- Error propagation after taking the physical derivative in the frozen frame.
-- x,y and X,Y are the two true and polynomial tangent coordinates.
theorem tangent_difference {x y X Y s a b u e : ℝ}
    (he : 0 < e) (hs : |s| = 1)
    (ha : -2*s*(x+b*y) = 1/a)
    (hx : |x-X| ≤ 3*e) (hy : |y-Y| ≤ 3*e) (hY : |Y| ≤ 7/1000)
    (hb : |b| ≤ 16/1000) (hu : |b-u| ≤ 71*e) :
    |-2*s*(X+u*Y)-1/a| < 8*e := by
  have ht : -2*s*(X+u*Y)-1/a = 2*s*((x-X)+b*(y-Y)+(b-u)*Y) := by rw [← ha]; ring
  have h1 : |b*(y-Y)| ≤ 16/1000*(3*e) := by
    rw [abs_mul]
    exact mul_le_mul hb hy (abs_nonneg _) (by norm_num)
  have h2 : |(b-u)*Y| ≤ 71*e*(7/1000) := by
    rw [abs_mul]
    exact mul_le_mul hu hY (abs_nonneg _) (by positivity)
  rw [ht,abs_mul,abs_mul,hs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [abs_add_le (x-X) (b*(y-Y)), abs_add_le ((x-X)+b*(y-Y)) ((b-u)*Y),h1,h2,hx,he]

theorem local_budget {w s M : ℝ} (hs : s ≤ 7/10) (hM : M ≤ 10^38)
    (hw : w ≤ s + 61/10^42*M) (hw0 : 0 ≤ w) : w^2 < 4095/8192 := by
  have h : w ≤ 7061/10000 := by linarith only [hw,hs,hM]
  exact lt_of_le_of_lt (pow_le_pow_left₀ hw0 h 2) (by norm_num)

#print axioms tangent_difference
#print axioms local_budget

end
end Filter133.Tangent
