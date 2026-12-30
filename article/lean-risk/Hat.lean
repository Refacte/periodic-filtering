import Taper
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Periodic.Hat
open Periodic.Taper
noncomputable section
set_option maxHeartbeats 1200000

/-- An affine density factor integrated against the normalized exponential over one cell. -/
theorem affine_cell {l : ℝ} (hl : 0 < l) (u v : ℝ) :
    (∫ t in (0:ℝ)..1, l * (u*t+v) * Real.exp (-(l*t))) =
      v + u/l - (u+v+u/l)*Real.exp (-l) := by
  let F := fun t : ℝ => - (u*t+v+u/l) * Real.exp (-(l*t))
  have hd (t : ℝ) : HasDerivAt F (l * (u*t+v) * Real.exp (-(l*t))) t := by
    have a := ((((hasDerivAt_id' t).const_mul u).add_const v).add_const (u/l)).neg
    have b := (((hasDerivAt_id' t).const_mul l).neg).exp
    have q := a.mul b
    apply q.congr_deriv
    simp only [Pi.neg_apply]
    field_simp
    ring
  have hc : Continuous (fun t : ℝ => l * (u*t+v) * Real.exp (-(l*t))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  dsimp [F]
  simp only [mul_zero, mul_one,neg_zero,Real.exp_zero]
  ring

/-- On the half-line, only the right half of the initial hat is present. -/
def hat (p : ℝ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then ∫ t in (0:ℝ)..1, (1-t)*p t else mass p j

def expPole (c l x : ℝ) := c*l*Real.exp (-(l*x))

theorem hat_initial (c : ℝ) {l : ℝ} (hl : 0 < l) :
    hat (expPole c l) 0 = c - c*(1-Real.exp (-l))/l := by
  unfold hat
  rw [if_pos rfl]
  calc
    _ = c * (∫ t in (0:ℝ)..1, l * ((-1)*t+1) * Real.exp (-(l*t))) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [expPole]
      ring
    _ = _ := by rw [affine_cell hl];ring

theorem hat_successor (c : ℝ) {l : ℝ} (hl : 0 < l) (n : ℕ) :
    hat (expPole c l) (n+1) = c*(1-Real.exp (-l))^2/l * Real.exp (-l)^n := by
  let r := Real.exp (-l)
  unfold hat
  rw [if_neg (Nat.succ_ne_zero n),Nat.cast_add,Nat.cast_one]
  calc
    _ = (c*r^n) * (∫ t in (0:ℝ)..1, l * ((1-r)*t+r) * Real.exp (-(l*t))) := by
      rw [← intervalIntegral.integral_const_mul,mass]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [expPole]
      have hx : -(l*((n:ℝ)+1-1+t)) = (n:ℝ)*(-l) + -(l*t) := by ring
      have hy : -(l*((n:ℝ)+1+t)) = (n:ℝ)*(-l) + (-l + -(l*t)) := by ring
      rw [hx,hy,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_nat_mul]
      unfold r
      ring
    _ = _ := by rw [affine_cell hl];unfold r;ring

theorem hat_mass (c : ℝ) {l : ℝ} (hl : 0 < l) : HasSum (hat (expPole c l)) c := by
  have he : Real.exp (-l) < 1 := by
    rw [← Real.exp_zero,Real.exp_lt_exp]
    linarith
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos _).le he).mul_left
    (c*(1-Real.exp (-l))^2/l)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one,Finset.sum_singleton,hat_initial c hl,hat_successor c hl]
  have u : 0 < 1 - Real.exp (-l) := sub_pos.mpr he
  have hz : c - (c - c*(1-Real.exp (-l))/l) = c*(1-Real.exp (-l))^2/l * (1-Real.exp (-l))⁻¹ := by
    rw [sub_sub_cancel]; field_simp
  rw [hz]
  exact h

theorem hat_first (c : ℝ) {l : ℝ} (hl : 0 < l) :
    HasSum (Moments.first (hat (expPole c l))) (c/l) := by
  have he : Real.exp (-l) < 1 := by
    rw [← Real.exp_zero,Real.exp_lt_exp]
    linarith
  have hu : ‖Real.exp (-l)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact he
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hu).mul_left
    (c*(1-Real.exp (-l))^2/l)
  have u := sub_pos.mpr he
  have hz : c*(1-Real.exp (-l))^2/l * (1/(1-Real.exp (-l))^(1+1)) = c/l := by
    rw [show (1+1:ℕ) = 2 by rfl];field_simp
  rw [hz] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton,Moments.first,Nat.cast_zero,zero_mul,sub_zero]
  apply h.congr_fun
  intro n
  rw [hat_successor c hl,Nat.choose_one_right]
  ring

variable {ι : Type*}

def profile (s : Finset ι) (a l : ι → ℝ) (x : ℝ) :=
  ∑ i ∈ s, a i * Real.exp (-(l i*x))

def recent (s : Finset ι) (a l : ι → ℝ) (k x : ℝ) :=
  (1-cut ((x-4*k)/k))*profile s a l x

theorem profile_cont (s : Finset ι) (a l : ι → ℝ) : Continuous (profile s a l) := by
  unfold profile
  fun_prop

theorem recent_cont (s : Finset ι) (a l : ι → ℝ) (k : ℝ) :
    Continuous (recent s a l k) := by
  have h := profile_cont s a l
  unfold recent cut shape factor level
  fun_prop

theorem hat_sum (s : Finset ι) (p : ι → ℝ → ℝ) (hp : ∀ i ∈ s, Continuous (p i)) (j : ℕ) :
    hat (fun x => ∑ i ∈ s, p i x) j = ∑ i ∈ s, hat (p i) j := by
  by_cases h : j = 0
  · simp only [hat,if_pos h,Finset.mul_sum]
    apply intervalIntegral.integral_finset_sum
    intro i hi
    have u := hp i hi
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  · simp only [hat,if_neg h,mass,Finset.mul_sum,← Finset.sum_add_distrib]
    apply intervalIntegral.integral_finset_sum
    intro i hi
    have u := hp i hi
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem hat_add {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) (j : ℕ) :
    hat (fun x => p x + q x) j = hat p j + hat q j := by
  by_cases h : j = 0
  · simp only [hat,if_pos h,mul_add]
    apply intervalIntegral.integral_add <;> exact Continuous.intervalIntegrable (by fun_prop) _ _
  · simp only [hat,if_neg h,mass,mul_add]
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    ring

theorem hats_profile (s : Finset ι) (a l : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i) (j : ℕ) :
    hat (profile s a l) j = ∑ i ∈ s, hat (expPole (a i/l i) (l i)) j := by
  rw [← hat_sum s (fun i => expPole (a i/l i) (l i)) (by
    intro i _
    unfold expPole
    fun_prop)]
  have e : profile s a l = fun x => ∑ i ∈ s, expPole (a i/l i) (l i) x := by
    funext x
    apply Finset.sum_congr rfl
    intro i hi
    rw [expPole,div_mul_cancel₀ _ (hl i hi).ne']
  rw [e]

theorem total_mass (s : Finset ι) (a l : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i) :
    HasSum (hat (profile s a l)) (∑ i ∈ s, a i / l i) := by
  have h : HasSum (fun j => ∑ i ∈ s, hat (expPole (a i/l i) (l i)) j) (∑ i ∈ s, a i / l i) :=
    hasSum_sum (fun i hi => hat_mass _ (hl i hi))
  exact h.congr_fun (hats_profile s a l hl)

theorem total_first (s : Finset ι) (a l : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i) :
    HasSum (Moments.first (hat (profile s a l))) (∑ i ∈ s, a i / l i / l i) := by
  have h : HasSum (fun j => ∑ i ∈ s, Moments.first (hat (expPole (a i/l i) (l i))) j)
      (∑ i ∈ s, a i / l i / l i) := hasSum_sum (fun i hi => hat_first _ (hl i hi))
  apply h.congr_fun
  intro j
  simp only [Moments.first,hats_profile s a l hl,Finset.mul_sum]

theorem hats_tail (a l : ℝ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    hat (density a l k) j = hats a l k j := by
  unfold hat hats
  by_cases h : j = 0
  · subst j
    rw [if_pos rfl,mass,Nat.cast_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    dsimp only
    rw [density_zero hk' (show 0-1+t ≤ 4*(k:ℝ) by linarith [ht.2]),zero_add]
    ring
  · rw [if_neg h]

theorem split_hats (s : Finset ι) (a l : ι → ℝ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    hat (profile s a l) j = hat (recent s a l k) j + bankHats s a l k j := by
  let p := fun i => density (a i) (l i) k
  have h : ∀ i ∈ s, Continuous (p i) := fun i _ => density_cont _ _ _
  have hp : Continuous (fun x => ∑ i ∈ s, p i x) := by
    unfold p density cut shape factor level
    fun_prop
  have he : profile s a l = (fun x => recent s a l k x + ∑ i ∈ s, p i x) := by
    funext x
    dsimp [recent,profile,p,density]
    rw [← Finset.sum_mul]
    ring
  rw [he,hat_add (recent_cont s a l k) hp,hat_sum s p h]
  simp only [p,hats_tail _ _ hk,bankHats]

#print axioms affine_cell
#print axioms hat_initial
#print axioms hat_successor
#print axioms hat_mass
#print axioms hat_first
#print axioms profile_cont
#print axioms recent_cont
#print axioms hat_sum
#print axioms hat_add
#print axioms hats_profile
#print axioms total_mass
#print axioms total_first
#print axioms hats_tail
#print axioms split_hats
end
end Periodic.Hat
