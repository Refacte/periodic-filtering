import OffsetSmall
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Periodic.OffsetThreshold
noncomputable section
open Offset OffsetSmall Taper
set_option maxHeartbeats 2000000

def integrand (k l t : ℝ) := (t*cut (t/k))*Real.exp (l*(2-t)) +
    ((1-t)*cut ((1+t)/k))*Real.exp (l*(1-t))
def D (k l : ℝ) := k^4 * ∫ t in (0:ℝ)..1, integrand k l t

theorem continuous (k : ℝ) : Continuous (D k) := by
  have h : Continuous (integrand k).uncurry := by
    unfold Function.uncurry integrand cut shape factor level
    fun_prop
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h 0 1)

theorem strictly {k : ℝ} (hk : 0 < k) : StrictMono (D k) := by
  intro a b h
  have hc (l : ℝ) : Continuous (integrand k l) := by
    unfold integrand cut shape factor level
    fun_prop
  apply mul_lt_mul_of_pos_left _ (pow_pos hk 4)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (hc a).continuousOn (hc b).continuousOn
  · rintro t ⟨h0,h1⟩
    have n := sub_nonneg.mpr h1
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.le (by linarith : 0 ≤ 2-t)))
        (mul_nonneg h0.le (cut_mem _).1)
    · exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.le n))
        (mul_nonneg n (cut_mem _).1)
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_⟩
    have hp : 0 < cut (1/k) := by
      have h1 : 0 < level (1/k) := lt_min zero_lt_one (lt_max_of_lt_right (by positivity))
      have h2 := sub_nonneg.mpr (level_mem (1/k)).2
      unfold cut shape factor
      positivity
    rw [one_div] at hp
    norm_num [integrand]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hp

theorem normalize {k : ℝ} (hk : 0 < k) (a l : ℝ) :
    mass (density a l k) (4*k+2-1) = F k a l * D k l := by
  have he (x : ℝ) : density a l k (4*k+x) =
      a * Real.exp (-(l*(4*k+2))) * (cut (x/k)*Real.exp (l*(2-x))) := by
    rw [density,add_sub_cancel_left,show -(l*(4*k+x)) = -(l*(4*k+2))+l*(2-x) by ring,Real.exp_add]
    ring
  unfold mass D F
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hk.ne'),← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show 4*k+2-1-1+t = 4*k+t by ring,show 4*k+2-1+t = 4*k+(1+t) by ring,he,he,
    show 2-(1+t) = 1-t by ring]
  unfold integrand
  ring

theorem box {k l : ℝ} (hk : 2 ≤ k) (hl : 0 ≤ l) (hu : l ≤ 1/4) :
    B (1/k) l (l^2/2) ≤ D k l ∧ D k l ≤ B (1/k) l (l^2) := by
  have hp : 0 < k := by linarith
  have hs := sandwich zero_le_one hl hu hk
  rw [normalize hp] at hs
  have hf : 0 < F k 1 l := by unfold F; positivity
  exact ⟨le_of_mul_le_mul_left hs.1 hf,le_of_mul_le_mul_left hs.2 hf⟩

theorem endpoint {k : ℕ} (hk : 5 ≤ k) (hk' : k ≤ 7) :
    D k (1/64) < 3 * Q (2*(1/(k:ℝ))) ∧ 3 * Q (2*(1/(k:ℝ))) < D k (1/4) := by
  have hn : (2:ℝ) ≤ k := by exact_mod_cast show 2 ≤ k by omega
  have e : k = 5 ∨ k = 6 ∨ k = 7 := by omega
  constructor
  · apply lt_of_le_of_lt (box hn (by norm_num : (0:ℝ) ≤ 1/64) (by norm_num)).2
    rcases e with rfl|rfl|rfl <;> norm_num [Q,B]
  · apply lt_of_lt_of_le _ (box hn (by norm_num : (0:ℝ) ≤ 1/4) le_rfl).1
    rcases e with rfl|rfl|rfl <;> norm_num [Q,B]

theorem criterion {a l : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    {k : ℕ} (hk : 2 ≤ k) :
    heights a l k (4*k+2) = 3/32 * samples a l k (4*k+2) ↔
      3 * Q (2*(1/(k:ℝ))) ≤ D k l := by
  let j := 4*k+2
  have h1 : 1 ≤ j := by unfold j;omega
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hj : (j:ℝ) = 4*(k:ℝ)+2 := by unfold j;norm_cast
  have kp : 0 < (k:ℝ) := by linarith
  have hp : 0 < F k a l := by unfold F; positivity
  have left : 3/16 * density a l k (4*(k:ℝ)+2) ≤ mass (density a l k) (4*(k:ℝ)+2-1)
      ↔ 3 * Q (2*(1/(k:ℝ))) ≤ D k l := by
    rw [anchor h2,normalize kp,mul_le_mul_iff_right₀ hp]
  have right := Taper.right_hat ha.le hl hu kp (j:=4*(k:ℝ)+2)
  have hn := Taper.density_nn ha.le l k (4*(k:ℝ)+2)
  change heights a l k j = 3/32 * samples a l k j ↔ _
  unfold heights Cap.tail hats samples
  rw [Nat.cast_sub h1,Nat.cast_one,Nat.cast_add j 1,Nat.cast_one,hj,← left]
  constructor
  · intro h
    have e : Cap.height (density a l k (4*(k:ℝ)+2)) (mass (density a l k) (4*(k:ℝ)+2-1))
        (mass (density a l k) (4*(k:ℝ)+2+1)) ≤ mass (density a l k) (4*(k:ℝ)+2-1)/2 :=
      (min_le_right _ _).trans (min_le_left _ _)
    rw [h] at e
    linarith
  · intro h
    exact Cap.capped (by linarith) (by linarith)

/-- The threshold is independent of the positive amplitude. Equality of the
left constraint and cap belongs to the uncut side. -/
theorem crossing {k : ℕ} (hk : 5 ≤ k) (hk' : k ≤ 7) :
    ∃! r : ℝ, r ∈ Set.Ioo (1/64:ℝ) (1/4) ∧ D k r = 3*Q (2*(1/(k:ℝ))) ∧
      ∀ a l : ℝ, 0 < a → 0 ≤ l → l ≤ 1/4 →
      (heights a l k (4*k+2) = 3/32 * samples a l k (4*k+2) ↔ r ≤ l) ∧
      (heights a l k (4*k+2) < 3/32 * samples a l k (4*k+2) ↔ l < r) := by
  have hn : 0 < (k:ℝ) := by exact_mod_cast show 0 < k by omega
  have e : 3*Q (2*(1/(k:ℝ))) ∈ Set.Ioo (D k (1/64)) (D k (1/4)) := endpoint hk hk'
  obtain ⟨r,hr,he⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)/64 ≤ 1/4)
    (continuous k).continuousOn e
  refine ⟨r,⟨hr,he,?_⟩,?_⟩
  · intro a l ha hl hu
    have h := criterion ha hl hu (k:=k) (by omega)
    rw [← he,(strictly hn).le_iff_le] at h
    refine ⟨h,?_⟩
    exact (height_box ha.le l k (4*k+2)).2.lt_iff_ne.trans ((not_congr h).trans not_le)
  · intro y hy
    exact (strictly hn).injective (hy.2.1.trans he.symm)

def lower (k : ℕ) : ℝ :=
  if k = 5 then 224/10000 else if k = 6 then 143/1000 else 220/1000
def upperRate (k : ℕ) : ℝ :=
  if k = 5 then 226/10000 else if k = 6 then 151/1000 else 236/1000

/-- Elementary quadratic bounds already separate the three crossings. -/
theorem bracket {k : ℕ} (hk : 5 ≤ k) (hk' : k ≤ 7) {r : ℝ}
    (hr : D k r = 3*Q (2*(1/(k:ℝ)))) :
    r ∈ Set.Ioo (lower k) (upperRate k) := by
  have hn : (2:ℝ) ≤ k := by exact_mod_cast show 2 ≤ k by omega
  have sm := strictly (k:=(k:ℝ)) (by linarith)
  have e : k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have el : 0 ≤ lower k ∧ lower k ≤ 1/4 ∧ 0 ≤ upperRate k ∧ upperRate k ≤ 1/4 := by
    rcases e with rfl|rfl|rfl <;> norm_num [lower,upperRate]
  constructor
  · apply sm.lt_iff_lt.mp
    rw [hr]
    apply lt_of_le_of_lt (box hn el.1 el.2.1).2
    rcases e with rfl|rfl|rfl <;> norm_num [Q,B,lower]
  · apply sm.lt_iff_lt.mp
    rw [hr]
    apply lt_of_lt_of_le _ (box hn el.2.2.1 el.2.2.2).1
    rcases e with rfl|rfl|rfl <;> norm_num [Q,B,upperRate]

#print axioms continuous
#print axioms strictly
#print axioms normalize
#print axioms box
#print axioms endpoint
#print axioms criterion
#print axioms crossing
#print axioms bracket
end
end Periodic.OffsetThreshold
