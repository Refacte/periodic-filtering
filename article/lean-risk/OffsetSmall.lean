import Offset
namespace Periodic.OffsetSmall
noncomputable section
open Offset Taper
set_option maxHeartbeats 3000000

def W (z b c x : ℝ) := x^4 * Q (z*x) * (1+b*(2-x)+c*(2-x)^2)
def B (z b c : ℝ) :=
  let X := 1+2*b+4*c
  let Y := -b-4*c
  31/15*(35*X)+3*(35*Y-84*z*X)+127/28*(35*c-84*z*Y+70*z^2*X)+
    85/12*(-84*z*c+70*z^2*Y-20*z^3*X)+511/45*(70*z^2*c-20*z^3*Y)+93/5*(-20*z^3*c)

theorem average (z r s : ℝ) :
    (∫ t in (0:ℝ)..1, t*W z r s t + (1-t)*W z r s (1+t)) = B z r s := by
  let X := 1+2*r+4*s
  let Y := -r-4*s
  let a := 35*X
  let b := 35*Y-84*z*X
  let c := 35*s-84*z*Y+70*z^2*X
  let d := -84*z*s+70*z^2*Y-20*z^3*X
  let e := 70*z^2*s-20*z^3*Y
  let f := -20*z^3*s
  let F := fun t : ℝ => a*primitive 4 t+b*primitive 5 t+c*primitive 6 t+
       d*primitive 7 t+e*primitive 8 t+f*primitive 9 t
  have hd (x : ℝ) : HasDerivAt F (x*W z r s x + (1-x)*W z r s (1+x)) x := by
    have h1 := ((derivative 4 x).const_mul a).add ((derivative 5 x).const_mul b)
    have h2 := (h1.add ((derivative 6 x).const_mul c)).add ((derivative 7 x).const_mul d)
    have h3 := (h2.add ((derivative 8 x).const_mul e)).add ((derivative 9 x).const_mul f)
    apply h3.congr_deriv
    unfold a b c d e f X Y moment W Q
    ring
  have hc : Continuous (fun t => t*W z r s t + (1-t)*W z r s (1+t)) := by
    unfold W Q
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable _ _)]
  unfold F a b c d e f X Y primitive B
  norm_num
  ring

theorem lower_exp {v : ℝ} (hv : 0 ≤ v) : 1+v+v^2/2 ≤ Real.exp v := by
  rcases hv.eq_or_lt with rfl|hp
  · simp
  let f := fun t : ℝ => Real.exp t-(1+t+t^2/2)
  let d := fun t : ℝ => Real.exp t-(1+t)
  have hd (t : ℝ) : HasDerivAt f (d t) t := by
    have g := hasDerivAt_id' t
    apply ((Real.hasDerivAt_exp t).sub
      ((g.const_add (1:ℝ)).add ((g.pow 2).div_const 2))).congr_deriv
    unfold d
    norm_num
  have hc : Continuous f := by unfold f;fun_prop
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f d hp hc.continuousOn (fun t _ => hd t)
  have hn : 0 ≤ d t := by unfold d;linarith [Real.add_one_le_exp t]
  rw [sub_zero,eq_div_iff hp.ne'] at e
  have hh := mul_nonneg hn hp.le
  rw [e] at hh
  unfold f at hh
  simpa using hh

def F (k a l : ℝ) := a * Real.exp (-(l*(4*k+2))) / k^4

theorem pair {a l k : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    (hk : 2 ≤ k) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) :
    F k a l * W (1/k) l (l^2/2) x ≤ density a l k (4*k+x) ∧
    density a l k (4*k+x) ≤ F k a l * W (1/k) l (l^2) x := by
  have hn : 0 ≤ l*(2-x) := mul_nonneg hl (sub_nonneg.mpr hx.2)
  have hm : l*(2-x) ≤ 1/2 := by nlinarith [hx.1]
  let p := a * Real.exp (-(l*(4*k+2))) * cut (x/k)
  have hp : 0 ≤ p := mul_nonneg (mul_nonneg ha (Real.exp_nonneg _)) (cut_mem _).1
  have he : density a l k (4*k+x) = p * Real.exp (l*(2-x)) := by
    rw [density,add_sub_cancel_left,show -(l*(4*k+x)) = -(l*(4*k+2))+l*(2-x) by ring,Real.exp_add]
    unfold p
    ring
  rw [he]
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (lower_exp hn) hp)
    unfold F p W
    rw [at_height hk hx]
    ring
  · refine le_trans (mul_le_mul_of_nonneg_left (exponential hn hm) hp) (le_of_eq ?_)
    unfold F p W
    rw [at_height hk hx]
    ring

theorem anchor {k : ℝ} (hk : 2 ≤ k) (a l : ℝ) :
    3/16 * density a l k (4*k+2) = F k a l * (3*Q (2*(1/k))) := by
  rw [density,add_sub_cancel_left,at_height hk (show (2:ℝ) ∈ Set.Icc (0:ℝ) 2 by constructor <;> norm_num),
    mul_comm (1/k) 2]
  unfold F
  ring

theorem sandwich {a l k : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1/4) (hk : 2 ≤ k) :
    F k a l * B (1/k) l (l^2/2) ≤ mass (density a l k) (4*k+2-1) ∧
    mass (density a l k) (4*k+2-1) ≤ F k a l * B (1/k) l (l^2) := by
  let z := 1/k
  let c := F k a l
  let V := fun (v t : ℝ) => c*(t*W z l v t+(1-t)*W z l v (1+t))
  have hv (v : ℝ) : Continuous (V v) := by unfold V W Q; fun_prop
  have e (v : ℝ) : (∫ t in (0:ℝ)..1, V v t) = c*B z l v := by
    unfold V
    rw [intervalIntegral.integral_const_mul,average]
  let p := density a l k
  have hp : Continuous p := density_cont a l k
  let f := fun t : ℝ => t*p (4*k+2-1-1+t)+(1-t)*p (4*k+2-1+t)
  have hc : Continuous f := by unfold f; fun_prop
  have g (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      V (l^2/2) t ≤ f t ∧ f t ≤ V (l^2) t := by
    rcases ht with ⟨h0,h1⟩
    obtain ⟨l1,u1⟩ := pair ha hl hu hk t ⟨h0,by linarith⟩
    obtain ⟨l2,u2⟩ := pair ha hl hu hk (1+t) ⟨by linarith,by linarith⟩
    unfold f p V c z
    rw [show 4*k+2-1-1+t = 4*k+t by ring,show 4*k+2-1+t = 4*k+(1+t) by ring]
    constructor
    · apply le_trans (le_of_eq ?_)
        (add_le_add (mul_le_mul_of_nonneg_left l1 h0) (mul_le_mul_of_nonneg_left l2 (sub_nonneg.mpr h1)))
      ring
    · apply le_trans
        (add_le_add (mul_le_mul_of_nonneg_left u1 h0) (mul_le_mul_of_nonneg_left u2 (sub_nonneg.mpr h1))) (le_of_eq ?_)
      ring
  change c * B z l (l^2/2) ≤ (∫ t in (0:ℝ)..1, f t) ∧ (∫ t in (0:ℝ)..1, f t) ≤ c * B z l (l^2)
  rw [← e,← e]
  exact ⟨intervalIntegral.integral_mono_on zero_le_one ((hv _).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _) (fun t ht => (g t ht).1),
    intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
      ((hv _).intervalIntegrable _ _) (fun t ht => (g t ht).2)⟩

theorem inactive {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    {k : ℕ} (hk : 2 ≤ k)
    (h : 3*Q (2*(1/(k:ℝ))) ≤ B (1/(k:ℝ)) l (l^2/2)) :
    heights a l k (4*k+2) = 3/32 * samples a l k (4*k+2) := by
  let j := 4*k+2
  have h1 : 1 ≤ j := by unfold j;omega
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hj : (j:ℝ) = 4*(k:ℝ)+2 := by unfold j;norm_cast
  have hp : 0 ≤ F k a l := by unfold F;positivity
  have left : 3/16 * density a l k (4*(k:ℝ)+2) ≤ mass (density a l k) (4*(k:ℝ)+2-1) := by
    rw [anchor h2]
    exact (mul_le_mul_of_nonneg_left h hp).trans (sandwich ha hl hu h2).1
  have right := Taper.right_hat ha hl hu (by linarith : 0 < (k:ℝ)) (j:=4*(k:ℝ)+2)
  have h0 := Taper.density_nn ha l k (4*(k:ℝ)+2)
  change heights a l k j = 3/32 * samples a l k j
  unfold heights Cap.tail hats samples
  rw [Nat.cast_sub h1,Nat.cast_one,Nat.cast_add j 1,Nat.cast_one,hj]
  exact Cap.capped (by linarith) (by linarith)

theorem active {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    {k : ℕ} (hk : 2 ≤ k)
    (h : B (1/(k:ℝ)) l (l^2) < 3*Q (2*(1/(k:ℝ)))) :
    heights a l k (4*k+2) < 3/32 * samples a l k (4*k+2) := by
  let j := 4*k+2
  have h1 : 1 ≤ j := by unfold j;omega
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hj : (j:ℝ) = 4*(k:ℝ)+2 := by unfold j;norm_cast
  have kp : 0 < (k:ℝ) := by linarith
  have hp : 0 < F k a l := by unfold F;positivity
  have left : hats a l k (j-1) < 3/16 * samples a l k j := by
    unfold hats samples
    rw [Nat.cast_sub h1,Nat.cast_one,hj,anchor h2]
    exact (sandwich ha.le hl hu h2).2.trans_lt (mul_lt_mul_of_pos_left h hp)
  have t : heights a l k j ≤ hats a l k (j-1)/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  change heights a l k j < 3/32 * samples a l k j
  linarith

theorem one {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1/4) :
    heights a l 1 6 = 3/32 * samples a l 1 6 := by
  let p := density a l 1
  have hp : Continuous p := density_cont _ _ _
  have pe : p 6 = a*Real.exp (-(l*6)) := by
    unfold p density
    rw [after (by norm_num : (1:ℝ) ≤ (6-4*1)/1),mul_one]
  have h (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : p 6 ≤ p (5+t) := by
    rw [pe]
    unfold p density
    rw [after (by linarith [ht.1] : (1:ℝ) ≤ (5+t-4*1)/1),mul_one]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hl))) ha
  have m : p 6/2 ≤ mass p 5 := by
    have ht : Continuous (fun t : ℝ => (1-t)*p 6) := by fun_prop
    have he : (∫ t in (0:ℝ)..1, (1-t)*p 6) = p 6/2 := by
      have hd (x : ℝ) : HasDerivAt (fun t : ℝ => (t-t^2/2)*p 6) ((1-x)*p 6) x := by
        have g := hasDerivAt_id' x
        apply ((g.sub ((g.pow 2).div_const 2)).mul_const _).congr_deriv
        norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (ht.intervalIntegrable _ _)]
      ring
    rw [← he]
    have hc : Continuous (fun t : ℝ => t*p (5-1+t)+(1-t)*p (5+t)) := by fun_prop
    apply intervalIntegral.integral_mono_on zero_le_one (ht.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
    intro t ht'
    exact le_add_of_nonneg_of_le (mul_nonneg ht'.1 (density_nn ha _ _ _))
      (mul_le_mul_of_nonneg_left (h _ ht') (sub_nonneg.mpr ht'.2))
  have right : 1/2 * p 6 ≤ mass p (6+1) := Taper.right_hat ha hl hu (by norm_num)
  rw [show (6:ℝ)+1 = 7 by norm_num] at right
  have hn : 0 ≤ p 6 := density_nn ha _ _ _
  unfold heights Cap.tail hats samples
  norm_num only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.reduceSub]
  exact Cap.capped (by change 3*p 6 ≤ 16*mass p 5;linarith)
    (by change 3*p 6 ≤ 16*mass p 7;linarith)

/-- All positive slow rates give the uncut value at the second offset
for short windows. -/
theorem short {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 4) :
    heights a l k (4*k+2) = 3/32 * samples a l k (4*k+2) := by
  by_cases h : k = 1
  · subst k
    rw [Nat.cast_one]
    exact one ha hl hu
  apply inactive ha hl hu (by omega)
  have e : k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases e with rfl|rfl|rfl <;> norm_num [Q,B] <;> nlinarith [sq_nonneg l]

/-- In the middle range both outcomes are attained. -/
theorem mixed {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 5 ≤ k) (hk' : k ≤ 7) :
    heights a (1/64) k (4*k+2) < 3/32 * samples a (1/64) k (4*k+2) ∧
    heights a (1/4) k (4*k+2) = 3/32 * samples a (1/4) k (4*k+2) := by
  have e : k = 5 ∨ k = 6 ∨ k = 7 := by omega
  constructor
  · apply active ha (by norm_num) (by norm_num) (by omega)
    rcases e with rfl|rfl|rfl <;> norm_num [Q,B]
  · apply inactive ha.le (by norm_num) (by norm_num) (by omega)
    rcases e with rfl|rfl|rfl <;> norm_num [Q,B]


#print axioms average
#print axioms lower_exp
#print axioms pair
#print axioms anchor
#print axioms sandwich
#print axioms inactive
#print axioms active
#print axioms one
#print axioms short
#print axioms mixed
end
end Periodic.OffsetSmall
