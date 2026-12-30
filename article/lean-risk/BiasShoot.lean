import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Periodic.BiasShoot
open Finset
noncomputable section
set_option maxHeartbeats 1700000
variable {n : ℕ} {p q t : ℝ} {a b c : ℕ → ℝ}
open Real

/-- The total real square root allows a continuous extension in t.
At a terminal zero the argument of every square root is proved nonnegative. -/
def step (p q t : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 1 - √((t - q*(step p q t j)^2)/p)

theorem continuous (p q : ℝ) (n : ℕ) : Continuous (fun t => step p q t n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [step]
    exact continuous_const.sub
      (((continuous_id.sub (continuous_const.mul (ih.pow 2))).div_const p).sqrt)

theorem positive (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (ht : t ≤ p*q)
    (j : ℕ) : 0 < step p q t (j+1) := by
  rw [step]
  apply sub_pos.mpr
  apply (Real.sqrt_lt' zero_lt_one).mpr
  apply (div_lt_iff₀ hp).mpr
  nlinarith only [ht,mul_nonneg hq.le (sq_nonneg (step p q t j)),
    mul_lt_mul_of_pos_left (show q < 1 by linarith) hp]

theorem critical (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (n : ℕ) :
    0 ≤ step p q (p*q) n ∧ step p q (p*q) n < p := by
  induction n with
  | zero => exact ⟨le_rfl,hp⟩
  | succ j ih =>
    refine ⟨(positive hp hq hs le_rfl j).le, ?_⟩
    rw [step]
    have w : (step p q (p*q) j)^2 < p^2 := by nlinarith [ih.1,ih.2]
    have u : q < √((p*q-q*(step p q (p*q) j)^2)/p) := by
      apply (Real.lt_sqrt hq.le).mpr
      apply (lt_div_iff₀ hp).mpr
      nlinarith only [mul_lt_mul_of_pos_left w hq,congrArg (fun x => p*q*x) hs]
    linarith only [u,hs]

theorem terminal (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (n : ℕ) :
    ∃ t, 0 ≤ t ∧ t < p*q ∧ q*(step p q t n)^2 = t := by
  let f : ℝ → ℝ := fun t => q*(step p q t n)^2 - t
  have hf : Continuous f :=
    (continuous_const.mul ((continuous p q n).pow 2)).sub continuous_id
  have hl : 0 ≤ f 0 := by unfold f; rw [sub_zero]; positivity
  obtain ⟨hz,hw⟩ := critical hp hq hs n
  have hsq : (step p q (p*q) n)^2 < p := by nlinarith
  have hu : f (p*q) < 0 := by
    unfold f
    nlinarith only [mul_lt_mul_of_pos_left hsq hq]
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := intermediate_value_Icc' (mul_pos hp hq).le
    hf.continuousOn (show (0:ℝ) ∈ Set.Icc (f (p*q)) (f 0) from ⟨hu.le,hl⟩)
  refine ⟨t,h₁,h₂.lt_of_ne ?_,sub_eq_zero.mp ht⟩
  intro e
  rw [e] at ht
  exact hu.ne ht

theorem below (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (ht : t ≤ p*q)
    (z : q*(step p q t n)^2 = t) : ∀ j ≤ n, step p q t j < 1 := by
  have bound (x : ℝ) (h : q*x^2 ≤ t) : x < 1 := by
    by_contra! u
    have hq' := mul_lt_mul_of_pos_right (show p < 1 by linarith) hq
    nlinarith only [h,ht,hq',mul_le_mul_of_nonneg_left (show 1 ≤ x^2 by nlinarith) hq.le]
  have aux (k : ℕ) : ∀ j, j+k = n → step p q t j < 1 := by
    induction k with
    | zero =>
      intro j hj
      rw [Nat.add_zero] at hj
      rw [hj]
      exact bound _ z.le
    | succ k ih =>
      intro j hj
      have w := ih (j+1) (by omega)
      rw [step] at w
      have hrad : 0 < (t - q*(step p q t j)^2)/p :=
        Real.sqrt_pos.mp (by linarith only [w])
      have v := (lt_div_iff₀ hp).mp hrad
      rw [zero_mul] at v
      exact bound _ (sub_nonneg.mp v.le)
  exact fun j hj => aux (n-j) j (by omega)

#print axioms continuous
#print axioms positive
#print axioms critical
#print axioms terminal
#print axioms below
end
end Periodic.BiasShoot
