import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Filter94.Enclosure94
open Filter Topology Finset
set_option maxHeartbeats 1000000

/- Sensitivity for an infinite, row-dominant system at a fixed solution.
   One may take M to be the supremum without an attaining index. -/
theorem residualRow {x y z a b c v E M : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hm : 0 ≤ M)
    (hb : a + c + 3 ≤ b) (hu : b ≤ 16)
    (hx : |x| ≤ M) (hy : |y| ≤ M) (hz : |z| ≤ M)
    (hv : a*x+b*y+c*z = v) (he : |v| ≤ E) :
    16 * |y| ≤ 13 * M + E := by
  have f := mul_le_mul_of_nonneg_left hx ha
  have g := mul_le_mul_of_nonneg_left hz hc
  have h := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu)
  have k := mul_le_mul_of_nonneg_right hb hm
  rcases abs_cases y with ⟨hy', _⟩|⟨hy', _⟩
  · rw [hy'] at h ⊢
    nlinarith [le_abs_self v, mul_le_mul_of_nonneg_left (neg_le_abs x) ha,
      mul_le_mul_of_nonneg_left (neg_le_abs z) hc]
  · rw [hy'] at h ⊢
    nlinarith [neg_le_abs v, mul_le_mul_of_nonneg_left (le_abs_self x) ha,
      mul_le_mul_of_nonneg_left (le_abs_self z) hc]

theorem residualSup {f : ℕ → ℝ} {E M : ℝ}
    (hm : IsLUB (Set.range fun i => |f i|) M)
    (h : ∀ i, 16*|f i| ≤ 13*M+E) : M ≤ E/3 := by
  have hu : M ≤ (13*M+E)/16 := by
    apply hm.2
    rintro _ ⟨i,rfl⟩
    linarith [h i]
  linarith

theorem backward {f : ℕ → ℝ} {c r A K M : ℝ}
    (hc : 0 ≤ c) (hc' : c < 1) (hr : 0 ≤ r) (hk : 0 ≤ K)
    (hs : A + c*K*r ≤ K) (hb : ∀ i, |f i| ≤ M)
    (h : ∀ i, |f i| ≤ A*r^i+c*|f (i+1)|) (i : ℕ) :
    |f i| ≤ K*r^i := by
  have est (n : ℕ) : ∀ j, |f j| ≤ K*r^j + c^n*M := by
    induction n with
    | zero =>
      intro j
      rw [pow_zero, one_mul]
      exact (hb j).trans (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      intro j
      have k := mul_le_mul_of_nonneg_left (ih (j+1)) hc
      rw [pow_succ] at k
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_right hs (pow_nonneg hr j), h j]
  have lim := tendsto_const_nhds (x := K*r^i) |>.add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const M)
  simpa using ge_of_tendsto lim (Eventually.of_forall fun n => est n i)

theorem ratioTail {f : ℕ → ℝ} {M : ℝ} (hb : ∀ i, |f i| ≤ M)
    (h : ∀ i, |f i| ≤ 24/10^24*(7/10:ℝ)^i+1/5*|f (i+1)|) (i : ℕ) :
    |f i| ≤ 3/10^23 * (7/10:ℝ)^i :=
  backward (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb h i

theorem slopeTail {f : ℕ → ℝ} {M : ℝ} (hb : ∀ i, |f i| ≤ M)
    (h : ∀ i, |f i| ≤ 3/10^17*(9/10:ℝ)^i+1/5*|f (i+1)|) (i : ℕ) :
    |f i| ≤ 4/10^17 * (9/10:ℝ)^i :=
  backward (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hb h i

theorem pad : (10:ℝ)*(4/10^17/(45/100)+3/10^23/((45/100)*(5/10))) < 1/10^15 := by
  norm_num

#print axioms residualRow
#print axioms residualSup
#print axioms backward
#print axioms ratioTail
#print axioms slopeTail
#print axioms pad

end Filter94.Enclosure94
end
