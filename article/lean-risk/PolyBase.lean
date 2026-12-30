import PolySpec

namespace Periodic.PolyWindow
noncomputable section

open Setup Taper
set_option maxHeartbeats 1400000

theorem mem (b : Bool) (k : ℕ) (x : ℝ) : 0 ≤ w b k x ∧ w b k x ≤ 1 := by
  cases b
  · exact ⟨zero_le_one, le_rfl⟩
  · simp only [w,if_true,Variance.reflect]
    exact cut_mem _

theorem bounded (b : Bool) (k j : ℕ) : 0 ≤ wt b k j ∧ wt b k j ≤ 1 := mem b k j

theorem decreasing (b : Bool) (k : ℕ) : Antitone (w b k) := by
  intro x y h
  cases b
  · exact le_rfl
  · simp only [w,if_true]
    exact sub_le_sub_left (cut_mono (div_le_div_of_nonneg_right
      (sub_le_sub_right h _) (by positivity))) _

theorem cont (b : Bool) (k : ℕ) : Continuous (w b k) := by
  cases b
  · exact continuous_const
  · unfold w
    simp only [if_true]
    unfold cut level shape factor
    fun_prop

/-- These polynomial derivatives only apply before clamping. -/
def d1 (z K : ℝ) := -(140 * z^3 * (1-z)^3) / K
def d2 (z K : ℝ) := 420 * z^2 * (1-z)^2 * (1-2*z) / K^2

theorem smooth (d K : ℝ) : Local.Cell (fun t => shape ((d-t)/K))
    (fun t => d1 ((d-t)/K) K) (fun t => d2 ((d-t)/K) K) := by
  refine ⟨by unfold shape factor; fun_prop, by unfold d1; fun_prop, ?_, ?_⟩
  · intro t _
    have q := ((hasDerivAt_id' t).const_sub d).div_const K
    simp_rw [septic]
    have e := ((((q.pow 4).const_mul 35).sub ((q.pow 5).const_mul 84)).add
      ((q.pow 6).const_mul 70)).sub ((q.pow 7).const_mul 20)
    convert e using 1
    unfold d1
    ring
  · intro t _
    have q := ((hasDerivAt_id' t).const_sub d).div_const K
    have e := ((((q.pow 3).const_mul 140).mul ((q.const_sub 1).pow 3)).neg).div_const K
    unfold d1 d2
    convert e using 1
    simp only [Pi.pow_apply]
    ring

theorem slope_factor {z : ℝ} (h : z ∈ Set.Icc (0:ℝ) 1) :
    140 * z^3 * (1-z)^3 * z ≤ 4 * shape z := by
  have hz := h.1
  have hp : 0 ≤ 1-z := sub_nonneg.mpr h.2
  have nn : 0 ≤ 4*z^4*z*(1+5*(1-z)+15*(1-z)^2) := by positivity
  unfold shape factor
  linarith only [nn]

theorem power_lower {z : ℝ} (h : z ≤ 1) : z^4 ≤ shape z := by
  have hp := sub_nonneg.mpr h
  unfold shape
  apply le_mul_of_one_le_right (by positivity)
  unfold factor
  linarith [sq_nonneg (1-z), pow_nonneg hp 3]

theorem positive {z : ℝ} (h : 0 < z) (u : z ≤ 1) : 0 < shape z :=
  lt_of_lt_of_le (by positivity : 0 < z^4) (power_lower u)

theorem left_bound {d K : ℝ} (hd : 0 < d) (hk : 0 < K) (hu : d ≤ K) :
    |d1 (d/K) K| ≤ 4 * shape (d/K) * (1/d) := by
  have z : d/K ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hk).mpr hu⟩
  have hz := sub_nonneg.mpr z.2
  rw [d1,abs_div,abs_neg,abs_of_pos hk,abs_of_nonneg (by positivity :
    0 ≤ 140 * (d/K)^3 * (1-d/K)^3)]
  apply (mul_le_mul_iff_left₀ hd).mp
  convert slope_factor z using 1 <;> field_simp

theorem first_bound {z d K : ℝ} (hd : 0 < d) (hk : 0 < K) (hu : d ≤ K)
    (h : z ∈ Set.Icc (0:ℝ) (d/K)) :
    |d1 z K| ≤ 140 * shape (d/K) * (1/d) := by
  have z0 := h.1
  have h1 := (div_le_one hk).mpr hu
  have hz := sub_nonneg.mpr (h.2.trans h1)
  rw [d1,abs_div,abs_neg,abs_of_pos hk,abs_of_nonneg (by positivity : 0 ≤ 140*z^3*(1-z)^3)]
  calc
    _ ≤ 140 * (d/K)^3 * 1^3 / K := by gcongr <;> linarith [h.2]
    _ = 140 * (d/K)^4 * (1/d) := by field_simp
    _ ≤ _ := by gcongr; exact power_lower h1

theorem second_bound {z d K : ℝ} (hd : 0 < d) (hk : 0 < K) (hu : d ≤ K)
    (h : z ∈ Set.Icc (0:ℝ) (d/K)) :
    |d2 z K| ≤ 420 * shape (d/K) * (1/d)^2 := by
  have z0 := h.1
  have h1 := (div_le_one hk).mpr hu
  have hz := sub_nonneg.mpr (h.2.trans h1)
  have e : |1-2*z| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [d2,abs_div,abs_mul,abs_of_nonneg (sq_nonneg K),
    abs_of_nonneg (by positivity : 0 ≤ 420*z^2*(1-z)^2)]
  calc
    _ ≤ 420 * (d/K)^2 * 1^2 * 1 / K^2 := by gcongr <;> linarith [h.2]
    _ = 420 * (d/K)^4 * (1/d)^2 := by field_simp
    _ ≤ _ := by gcongr; exact power_lower h1

#print axioms mem
#print axioms bounded
#print axioms decreasing
#print axioms cont
#print axioms smooth
#print axioms slope_factor
#print axioms power_lower
#print axioms positive
#print axioms left_bound
#print axioms first_bound
#print axioms second_bound
end
end Periodic.PolyWindow
