import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Filter129.Observations
open Module

-- Stack both endpoint jets and all readings along one fixed transcript in T.
-- The coordinates have already been multiplied by R^k and oriented.
theorem invisible {l m q : ℕ} (T : (Fin l → ℝ) →ₗ[ℝ] (Fin (2*m+q) → ℝ))
    (hd : 2*m+q < l) (A : ℝ) (ha : 0 < A) (x : Fin l → ℝ)
    (hx : ∀ i, x i < A) :
    ∃ u : Fin l → ℝ, T u = 0 ∧ (∀ i, |u i| ≤ A) ∧ ∃ j, x j + u j < 0 := by
  have ht : ¬ Function.Injective T := by
    intro hin
    have he := LinearMap.finrank_le_finrank_of_injective hin
    simp only [finrank_pi, Fintype.card_fin] at he
    exact (Nat.not_le_of_lt hd) he
  have hk : ∃ v : Fin l → ℝ, T v = 0 ∧ v ≠ 0 := by
    by_contra! h
    apply ht
    intro a b hab
    exact sub_eq_zero.mp (h (a-b) (by rw [map_sub,hab,sub_self]))
  obtain ⟨v,hv,hne⟩ := hk
  obtain ⟨a,ha0⟩ : ∃ a, v a ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
    ⟨a, Finset.mem_univ a⟩
  have hpos : 0 < |v j| := lt_of_lt_of_le (abs_pos.mpr ha0) (hj a (Finset.mem_univ a))
  have hj0 : v j ≠ 0 := abs_pos.mp hpos
  refine ⟨(-A / v j) • v, by rw [map_smul,hv,smul_zero], ?_, j, ?_⟩
  · intro i
    change |(-A/v j)*v i| ≤ A
    rw [abs_mul,abs_div,abs_neg,abs_of_pos ha,div_mul_eq_mul_div,div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_left (hj i (Finset.mem_univ i)) ha.le
  · change x j + (-A/v j)*v j < 0
    rw [div_mul_cancel₀ _ hj0]
    linarith [hx j]

theorem counts (s d : ℝ) (hs : 2000 ≤ s) (hd : 0 < d) :
    (1-10*d)*((7/4+d)*s-272) < (1-8*d)*((7/4-d)*s)-271 := by
  nlinarith [mul_nonneg (sq_nonneg d) (show 0 ≤ s by linarith),
    mul_nonneg hd.le (show 0 ≤ s-2000 by linarith)]

theorem sign_box (y approx wrap err reserve : ℝ) (h : |approx-y| ≤ wrap+err)
    (hr : wrap + err < reserve + approx) : 0 < reserve + y := by
  linarith [(abs_le.mp h).2]

#print axioms invisible
#print axioms counts
#print axioms sign_box
end Filter129.Observations
