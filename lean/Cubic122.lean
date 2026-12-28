import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Filter122.Cubic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- d is the displacement to the root and s the computed first correction.
-- No symmetry of the bilinear map is needed.
theorem bilinear (R : E →L[ℝ] E) (B : E →L[ℝ] E →L[ℝ] E)
    (L a b : ℝ) (hL : 0 ≤ L)
    (hB : ∀ x y, ‖R (B x y)‖ ≤ L * ‖x‖ * ‖y‖)
    (s d : E) (ha : ‖d‖ ≤ a) (hb : ‖s-d‖ ≤ b) :
    ‖R (B s s) - R (B d d)‖ ≤ L * (2*a+b) * b := by
  have hs : ‖s‖ ≤ a+b := by linarith [norm_sub_norm_le s d]
  have eq : R (B s s) - R (B d d) = R (B (s-d) d) + R (B s (s-d)) := by
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  have ha' := (norm_nonneg d).trans ha
  have hb' := (norm_nonneg _).trans hb
  have h1 := (hB (s-d) d).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hb hL) ha (norm_nonneg _) (mul_nonneg hL hb'))
  have h2 := (hB s (s-d)).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hs hL) hb (norm_nonneg _) (mul_nonneg hL (add_nonneg ha' hb')))
  linarith only [h1,h2]

-- U(X) = u, DU(X) = A, D²U(X) = B, R is a left inverse of A.
theorem predictor (R A : E →L[ℝ] E) (hI : ∀ x, R (A x) = x)
    (u s d : E) (p m : ℝ)
    (hr : ‖u+A s‖ ≤ p) (ht : ‖R (u+A d)‖ ≤ m) :
    ‖s-d‖ ≤ m + ‖R‖ * p := by
  have eq : R (u+A s) - R (u+A d) = s-d := by
    simp only [map_add,hI]
    abel
  rw [← eq]
  have h := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  exact (norm_sub_le _ _).trans ((add_le_add h ht).trans_eq (add_comm _ _))

-- The residual test includes the full linear part after both solves.
theorem corrected (R A : E →L[ℝ] E) (hI : ∀ x, R (A x) = x)
    (B : E →L[ℝ] E →L[ℝ] E) (u s t d : E) (L H a b q : ℝ)
    (hL : 0 ≤ L) (hB : ∀ x y, ‖R (B x y)‖ ≤ L * ‖x‖ * ‖y‖)
    (ha : ‖d‖ ≤ a) (hb : ‖s-d‖ ≤ b)
    (hr : ‖u+A (s+t) + (2⁻¹ : ℝ) • B s s‖ ≤ q)
    (ht : ‖R (u+A d + (2⁻¹ : ℝ) • B d d)‖ ≤ H * a^3 / 6) :
    ‖s+t-d‖ ≤ L * (a+b/2) * b + H * a^3 / 6 + ‖R‖ * q := by
  have eq : R (u+A (s+t) + (2⁻¹ : ℝ) • B s s) -
      R (u+A d + (2⁻¹ : ℝ) • B d d) -
      (2⁻¹ : ℝ) • (R (B s s) - R (B d d)) = s+t-d := by
    simp only [map_add,map_smul,hI,smul_sub]
    abel
  rw [← eq]
  have h1 := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have h2 := (norm_sub_le _ _).trans (add_le_add h1 ht)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith only [h2, bilinear R B L a b hL hB s d ha hb]

#print axioms bilinear
#print axioms predictor
#print axioms corrected

-- Decimal powers refer to residual tolerances, not working digits.
noncomputable def first (a : ℝ) (p : ℕ) : ℝ :=
  16 * 10^20 * a^2 + 31 * 10^17 / 10^p

noncomputable def nextError (a b : ℝ) (q : ℕ) : ℝ :=
  31 * 10^20 * (a+b/2) * b + 11 * 10^23 * a^3 / 6 + 31 * 10^17 / 10^q

set_option exponentiation.threshold 2048 in
set_option maxHeartbeats 2000000 in
theorem schedule (a b c d e f g : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (ha' : a ≤ 1 / 10^68)
    (hab : b ≤ first a 130) (hbc : c ≤ nextError a b 175)
    (hcd : d ≤ first c 300) (hde : e ≤ nextError c d 480)
    (hef : f ≤ first e 835) (hfg : g ≤ nextError e f 1168) :
    b ≤ 4/10^112 ∧ c ≤ 4/10^157 ∧ d ≤ 4/10^282 ∧ e ≤ 5/10^417 ∧
    f ≤ 5/10^812 ∧ g < 3/10^1142 ∧ 2*10^8*g < 1/10^1133 := by
  have hb' : b ≤ 4/10^112 := calc
    b ≤ first a 130 := hab
    _ ≤ first (1/10^68) 130 := by unfold first; gcongr
    _ ≤ _ := by norm_num [first]
  have hc' : c ≤ 4/10^157 := calc
    c ≤ nextError a b 175 := hbc
    _ ≤ nextError (1/10^68) (4/10^112) 175 := by unfold nextError; gcongr
    _ ≤ _ := by norm_num [nextError]
  have hd' : d ≤ 4/10^282 := calc
    d ≤ first c 300 := hcd
    _ ≤ first (4/10^157) 300 := by unfold first; gcongr
    _ ≤ _ := by norm_num [first]
  have he' : e ≤ 5/10^417 := calc
    e ≤ nextError c d 480 := hde
    _ ≤ nextError (4/10^157) (4/10^282) 480 := by unfold nextError; gcongr
    _ ≤ _ := by norm_num [nextError]
  have hf' : f ≤ 5/10^812 := calc
    f ≤ first e 835 := hef
    _ ≤ first (5/10^417) 835 := by unfold first; gcongr
    _ ≤ _ := by norm_num [first]
  have hg' : g < 3/10^1142 := calc
    g ≤ nextError e f 1168 := hfg
    _ ≤ nextError (5/10^417) (5/10^812) 1168 := by unfold nextError; gcongr
    _ < _ := by norm_num [nextError]
  refine ⟨hb', hc', hd', he', hf', hg', ?_⟩
  calc
    2*10^8*g ≤ 2*10^8*(3/10^1142 : ℝ) := by gcongr
    _ < _ := by norm_num
#print axioms schedule

set_option exponentiation.threshold 2048 in
set_option maxHeartbeats 2000000 in
theorem newtonSchedule (a b c d e f : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) (ha' : a ≤ 1 / 10^68)
    (hab : b ≤ first a 127) (hbc : c ≤ first b 197)
    (hcd : d ≤ first c 336) (hde : e ≤ first d 614) (hef : f ≤ first e 1168) :
    b ≤ 4/10^109 ∧ c ≤ 4/10^179 ∧ d ≤ 4/10^318 ∧ e ≤ 4/10^596 ∧
    f < 3/10^1142 ∧ 2*10^8*f < 1/10^1133 := by
  have hb' : b ≤ 4/10^109 := calc
    b ≤ first a 127 := hab
    _ ≤ first (1/10^68) 127 := by unfold first; gcongr
    _ ≤ _ := by norm_num [first]
  have hc' : c ≤ 4/10^179 := calc
    c ≤ first b 197 := hbc
    _ ≤ first (4/10^109) 197 := by unfold first; gcongr
    _ ≤ _ := by norm_num [first]
  have hd' : d ≤ 4/10^318 := calc
    d ≤ first c 336 := hcd
    _ ≤ first (4/10^179) 336 := by unfold first; gcongr
    _ ≤ _ := by norm_num [first]
  have he' : e ≤ 4/10^596 := calc
    e ≤ first d 614 := hde
    _ ≤ first (4/10^318) 614 := by unfold first; gcongr
    _ ≤ _ := by norm_num [first]
  have hf' : f < 3/10^1142 := calc
    f ≤ first e 1168 := hef
    _ ≤ first (4/10^596) 1168 := by unfold first; gcongr
    _ < _ := by norm_num [first]
  refine ⟨hb', hc', hd', he', hf', ?_⟩
  calc
    2*10^8*f ≤ 2*10^8*(3/10^1142 : ℝ) := by gcongr
    _ < _ := by norm_num
#print axioms newtonSchedule

end Filter122.Cubic

