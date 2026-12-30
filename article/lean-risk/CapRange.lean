import CapRate

namespace Periodic.CapRange
noncomputable section
open Taper Hat CapRate
set_option maxHeartbeats 1600000

def anchor (a l k : ℝ) (j : ℕ) := a / l * cut (((j:ℝ)-4*k)/k)

theorem pure_hat (a : ℝ) {l : ℝ} (hl : 0 < l) (k : ℝ) (j : ℕ) :
    mass (expPole (anchor a l k j) l) ((j:ℝ)+1) =
      threshold l * samples a l k j := by
  have h := hat_successor (anchor a l k j) hl j
  unfold hat at h
  rw [if_neg (Nat.succ_ne_zero j),Nat.cast_add,Nat.cast_one] at h
  rw [h,← Real.exp_nat_mul,show (j:ℝ)*(-l) = -(l*j) by ring]
  unfold threshold ratio samples density anchor
  field_simp

theorem compare_point {a l k : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hk : 0 < k)
    {j : ℕ} {x : ℝ} (h : (j:ℝ) ≤ x) :
    expPole (anchor a l k j) l x ≤ density a l k x := by
  have hm := cut_mono (div_le_div_of_nonneg_right (sub_le_sub_right h (4*k)) hk.le)
  unfold expPole anchor density
  have e : a/l*cut (((j:ℝ)-4*k)/k)*l*Real.exp (-(l*x)) =
      a*Real.exp (-(l*x))*cut (((j:ℝ)-4*k)/k) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem lower {a l k : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hk : 0 < k) (j : ℕ) :
    threshold l * samples a l k j ≤ hats a l k (j+1) := by
  rw [← pure_hat a hl, hats, Nat.cast_add,Nat.cast_one]
  unfold mass
  have h := density_cont a l k
  have h' : Continuous (expPole (anchor a l k j) l) := by unfold expPole; fun_prop
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro t ht
  refine add_le_add (mul_le_mul_of_nonneg_left (compare_point ha hl hk ?_) ht.1)
    (mul_le_mul_of_nonneg_left (compare_point ha hl hk ?_) (sub_nonneg.mpr ht.2)) <;>
    linarith [ht.1]

theorem exact_point (a : ℝ) {l k : ℝ} (hl : 0 < l) (hk : 0 < k)
    {j : ℕ} (hj : 5*k ≤ j) {x : ℝ} (h : (j:ℝ) ≤ x) :
    expPole (anchor a l k j) l x = density a l k x := by
  have u : 1 ≤ ((j:ℝ)-4*k)/k := by rw [le_div_iff₀ hk]; linarith
  have v : 1 ≤ (x-4*k)/k := by rw [le_div_iff₀ hk]; linarith
  rw [expPole,anchor,density,after u,after v]
  field_simp

theorem exact_hat (a : ℝ) {l k : ℝ} (hl : 0 < l) (hk : 0 < k)
    {j : ℕ} (hj : 5*k ≤ j) : hats a l k (j+1) = threshold l * samples a l k j := by
  rw [← pure_hat a hl,hats,Nat.cast_add,Nat.cast_one]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  dsimp only
  rw [exact_point a hl hk hj (show (j:ℝ) ≤ j+1-1+t by linarith [ht.1]),
    exact_point a hl hk hj (show (j:ℝ) ≤ j+1+t by linarith [ht.1])]

theorem offset_three {a l k : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hc : 3/16 ≤ threshold l) (hk : 0 < k) {j : ℕ} (hj : 4*k+3 ≤ (j:ℝ)) :
    heights a l k j = 3/32 * samples a l k j := by
  have j1 : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith)
  have nn : 0 ≤ samples a l k j := density_nn ha _ _ _
  apply Cap.capped
  · unfold hats samples
    rw [Nat.cast_sub j1,Nat.cast_one]
    unfold samples at nn
    linarith [left_hat ha hl.le hk hj]
  · linarith [lower ha hl hk j,mul_le_mul_of_nonneg_right hc nn]

theorem clipped {a l k : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hc : threshold l < 3/16) (hk : 0 < k) {j : ℕ} (hj : 5*k ≤ (j:ℝ)) :
    heights a l k j < 3/32 * samples a l k j := by
  have hn : 0 < samples a l k j := by
    rw [samples,density,after (show 1 ≤ ((j:ℝ)-4*k)/k by rw [le_div_iff₀ hk];linarith)]
    positivity
  have hm : heights a l k j ≤ hats a l k (j+1)/2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  rw [exact_hat a hl hk hj] at hm
  linarith [mul_lt_mul_of_pos_right hc hn]

/-- For every fixed positive amplitude and every positive window length,
the sharp universal range for no clipping after offset three is the
same as the range for eventual equality at any finite offset. -/
theorem exact_range :
    ∃ z : ℝ, 1.99541 < z ∧ z < 1.99543 ∧ threshold z = 3/16 ∧
      ∀ (a l k : ℝ), 0 < a → 0 < l → 0 < k →
        (l ≤ z ↔ ∀ j : ℕ, 4*k+3 ≤ j → heights a l k j = 3/32 * samples a l k j) ∧
        (z < l → ∀ j : ℕ, 5*k ≤ j → heights a l k j < 3/32 * samples a l k j) := by
  obtain ⟨z,hz,hz',e,h⟩ := critical
  refine ⟨z,hz,hz',e,?_⟩
  intro a l k ha hl hk
  have c (h' : z < l) : threshold l < 3/16 := lt_of_not_ge (mt (h l hl).mp (not_le.mpr h'))
  refine ⟨⟨fun h' _ hj => offset_three ha.le hl ((h l hl).mpr h') hk hj,?_⟩,
    fun h' _ hj => clipped ha hl (c h') hk hj⟩
  intro ht
  by_contra! hu
  obtain ⟨j,hj⟩ := exists_nat_gt (5*k+3)
  exact (clipped ha hl (c hu) hk (show 5*k ≤ j by linarith)).ne (ht j (by linarith))

#print axioms pure_hat
#print axioms compare_point
#print axioms lower
#print axioms exact_point
#print axioms exact_hat
#print axioms offset_three
#print axioms clipped
#print axioms exact_range
end
end Periodic.CapRange
