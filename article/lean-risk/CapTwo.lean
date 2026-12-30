import CapRange
namespace Periodic.CapTwo
open Taper CapRate CapRange
noncomputable section
set_option maxHeartbeats 1600000

def profile (l x : ℝ) := Real.exp (l*(2-x))*(x/2)^4

def left (l : ℝ) := mass (profile l) 1

def base (a l k : ℝ) := a * Real.exp (-(l*(4*k+2)))

theorem scale {p : ℝ → ℝ} (c r : ℝ) :
    mass (fun t => r*p t) c = r * mass p c := by
  unfold mass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  ring

theorem compare {p q : ℝ → ℝ} {b c : ℝ} (hp : Continuous p) (hq : Continuous q)
    (hc : ∀ t, 0 ≤ t → t ≤ 2 → p (b-1+t) ≤ q (c-1+t)) :
    mass p b ≤ mass q c := by
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  apply add_le_add (mul_le_mul_of_nonneg_left (hc t ht.1 (by linarith [ht.2])) ht.1)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
  have h := hc (1+t) (by linarith [ht.1]) (by linarith [ht.2])
  rwa [show b-1+(1+t)=b+t by ring,show c-1+(1+t)=c+t by ring] at h

theorem factor_shift (a l k t : ℝ) :
    density a l k (4*k+t) = base a l k * Real.exp (l*(2-t)) * cut (t/k) := by
  unfold density base
  rw [mul_assoc a (Real.exp (-(l*(4*k+2)))) (Real.exp (l*(2-t))),← Real.exp_add,show -(l*(4*k+2))+l*(2-t)=-(l*(4*k+t)) by ring,
    show 4*k+t-4*k=t by ring]

theorem lower_left {a k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (l : ℝ) :
    density a l k (4*k+2) * left l ≤ mass (density a l k) (4*k+1) := by
  unfold left
  rw [← scale]
  apply compare (by unfold profile; fun_prop) (density_cont a l k)
  intro t ht ht'
  rw [show (1:ℝ)-1+t=t by ring, show 4*k+1-1+t=4*k+t by ring, factor_shift a l k t,
    density,show 4*k+2-4*k=2 by ring]
  change base a l k * cut (2/k) * profile l t ≤ _
  rw [profile,show base a l k * cut (2/k) * (Real.exp (l*(2-t)) * (t/2)^4) =
    base a l k * Real.exp (l*(2-t)) * ((t/2)^4 * cut (2/k)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by unfold base; positivity)
  exact cut_lower (by positivity) (by positivity) (by linarith) (by exact le_of_eq (by ring))

theorem upper_left {a k : ℝ} (ha : 0 ≤ a) (hk : 0 < k) (l : ℝ) :
    mass (density a l k) (4*k+1) ≤ base a l k * (2/k)^4 * 35 * left l := by
  unfold left
  rw [← scale]
  apply compare (density_cont a l k) (by unfold profile; fun_prop)
  intro t ht ht'
  rw [show (1:ℝ)-1+t=t by ring, show 4*k+1-1+t=4*k+t by ring, factor_shift]
  calc
    _ ≤ base a l k * Real.exp (l*(2-t)) * (35*(t/k)^4) :=
      mul_le_mul_of_nonneg_left (cut_fourth (by positivity)) (by unfold base; positivity)
    _ = _ := by unfold profile; ring

theorem margin {a k : ℝ} (ha : 0 ≤ a) (hk : 2 ≤ k) (l : ℝ) :
    base a l k * (2/k)^4 * (35-168/k) ≤ density a l k (4*k+2) := by
  have hp : 0 < k := by linarith
  have h : 2/k ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  unfold density cut shape level
  rw [show 4*k+2-4*k=2 by ring,max_eq_right (show 0 ≤ 2/k by positivity),min_eq_right h,
    ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold base; positivity)
  unfold factor
  have ht : 0 ≤ (2/k)^2*(70-20*(2/k)) := mul_nonneg (sq_nonneg _) (by linarith)
  rw [show 168/k=84*(2/k) by ring]
  linarith

theorem passes {a l : ℝ} {k j : ℕ} (ha : 0 ≤ a) (hl : 0 < l) (hk : 1 ≤ k)
    (hj : 4*k+2 ≤ j) (hr : 3/16 ≤ threshold l) (hw : 3/16 ≤ left l) :
    heights a l k j = 3/32 * samples a l k j := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  by_cases h : 4*k+3 ≤ j
  · exact offset_three ha hl hr hp (by exact_mod_cast h)
  have e : j = 4*k+2 := by omega
  have e' : (j:ℝ) = 4*(k:ℝ)+2 := by exact_mod_cast e
  have nn : 0 ≤ samples a l k j := density_nn ha _ _ _
  apply Cap.capped
  · unfold hats samples
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,e',show 4*(k:ℝ)+2-1=4*k+1 by ring]
    linarith [lower_left ha hp l,
      mul_le_mul_of_nonneg_left hw (density_nn ha l k (4*k+2))]
  · linarith [lower ha hl hp j,mul_le_mul_of_nonneg_right hr nn]

theorem fails {a l : ℝ} {k : ℕ} (ha : 0 < a) (hk : 2 ≤ k)
    (h : 168 < (35-35*left l*(16/3))*(k:ℝ)) :
    heights a l k (4*k+2) < 3/32 * samples a l k (4*k+2) := by
  let j := 4*k+2
  have hp : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk' : 0 < (k:ℝ) := by linarith
  have e : (j:ℝ) = 4*(k:ℝ)+2 := by unfold j; norm_cast
  have u : hats a l k (j-1) < 3/16 * samples a l k j := by
    unfold hats samples
    rw [Nat.cast_sub (by unfold j;omega : 1 ≤ j),Nat.cast_one,e,
      show 4*(k:ℝ)+2-1=4*k+1 by ring]
    have z := (div_lt_iff₀ hk').mpr h
    have hm := mul_lt_mul_of_pos_left z
      (show 0 < base a l k * (2/(k:ℝ))^4 by unfold base; positivity)
    linarith [upper_left ha.le hk' l, margin ha.le hp l]
  have t : heights a l k j ≤ hats a l k (j-1)/2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  change heights a l k j < 3/32 * samples a l k j
  linarith

theorem exact_two {a l : ℝ} (ha : 0 < a) (hl : 0 < l) (N : ℕ) (hn : 1 ≤ N) :
    (∀ k ≥ N, ∀ j ≥ 4*k+2, heights a l k j = 3/32 * samples a l k j) ↔
      3/16 ≤ threshold l ∧ 3/16 ≤ left l := by
  refine ⟨fun ht => ⟨?_,?_⟩,fun ⟨hr,hw⟩ _ hk _ hj => passes ha.le hl (hn.trans hk) hj hr hw⟩
  · by_contra! h
    exact (clipped ha hl h (show 0 < (N:ℝ) by exact_mod_cast hn)
      (show 5*(N:ℝ) ≤ ((5*N+2:ℕ):ℝ) by push_cast;linarith)).ne
      (ht N le_rfl _ (by omega))
  · by_contra! h
    have g : 0 < 35-35*left l*(16/3) := by linarith
    obtain ⟨k,hk⟩ := exists_nat_gt (max (N+2:ℝ) (168/(35-35*left l*(16/3))))
    have kn : N+2 < k := by exact_mod_cast (max_lt_iff.mp hk).1
    have u := (div_lt_iff₀ g).mp (max_lt_iff.mp hk).2
    exact (fails ha (by omega : 2 ≤ k) (by rwa [mul_comm] at u)).ne
      (ht k (by omega) _ le_rfl)

#print axioms scale
#print axioms compare
#print axioms factor_shift
#print axioms lower_left
#print axioms upper_left
#print axioms margin
#print axioms passes
#print axioms fails
#print axioms exact_two
end
end Periodic.CapTwo
