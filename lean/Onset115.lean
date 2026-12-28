import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Filter115.Onset
open Filter Topology

noncomputable def loss (x : ℝ) : ℝ := (x-1)^2 / (1+x^2)

theorem loss_nonneg (x : ℝ) : 0 ≤ loss x := by
  unfold loss
  positivity

theorem loss_cost (x : ℝ) : loss x ≤ (x-1)^2 := by
  exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg x))

theorem loss_lt (x : ℝ) : loss x < 1 ↔ 0 < x := by
  unfold loss
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 1+x^2)]
  constructor <;> intro h <;> nlinarith

noncomputable def cost (y : ℕ → ℝ) (p j : ℕ) := (loss (y j)^2)^(p+1)

theorem costs_small (y : ℕ → ℝ) (hy : ∀ j, 0 < y j) (p j : ℕ) :
    0 ≤ cost y p j ∧ cost y p j ≤ (y j - 1)^2 := by
  have l := loss_nonneg (y j)
  have u := (loss_lt _).mpr (hy j)
  unfold cost
  refine ⟨by positivity, ?_⟩
  rw [← pow_mul]
  have h := pow_le_pow_of_le_one l u.le (show 1 ≤ 2*(p+1) by omega)
  rw [pow_one] at h
  exact h.trans (loss_cost _)

theorem norm_decay (y : ℕ → ℝ) (hs : Summable (fun j => (y j-1)^2))
    (hy : ∀ j, 0 < y j) :
    Tendsto (fun p => ∑' j, cost y p j) atTop (𝓝 0) := by
  have hg (j : ℕ) : Tendsto (fun p => cost y p j) atTop (𝓝 ((fun _ : ℕ => (0:ℝ)) j)) := by
    have l := loss_nonneg (y j)
    have u := (loss_lt _).mpr (hy j)
    have h : loss (y j)^2 < 1 := by nlinarith
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) h).comp (tendsto_add_atTop_nat 1)
  have hb : ∀ᶠ p in atTop, ∀ j, ‖cost y p j‖ ≤ (y j-1)^2 := by
    exact Eventually.of_forall fun p j => by
      rw [Real.norm_of_nonneg (costs_small y hy p j).1]
      exact (costs_small y hy p j).2
  simpa using tendsto_tsum_of_dominated_convergence (f := cost y)
    (g := fun _ => (0:ℝ)) hs hg hb

theorem complete (y : ℕ → ℝ) (hs : Summable (fun j => (y j-1)^2)) :
    (∀ j, 0 < y j) ↔ ∃ p, Summable (cost y p) ∧ (∑' j, cost y p j) < 1 := by
  constructor
  · intro hy
    obtain ⟨p,hp⟩ := ((norm_decay y hs hy).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).exists
    exact ⟨p, Summable.of_nonneg_of_le (fun j => (costs_small y hy p j).1)
      (fun j => (costs_small y hy p j).2) hs, hp⟩
  · rintro ⟨p,hp,h⟩ j
    have ht := hp.le_tsum j (fun k _ => by unfold cost; positivity)
    by_contra! e
    have hg : 1 ≤ loss (y j) := le_of_not_gt (fun hh => (not_lt.mpr e) ((loss_lt _).mp hh))
    have hc : 1 ≤ cost y p j := one_le_pow₀ (one_le_pow₀ hg)
    exact (not_lt_of_ge (hc.trans ht)) h

def onset230 (x : ℕ → ℝ) :=
  (∀ n ≥ 230, 0 < x n) ∧ ∀ a : ℕ, (∀ n ≥ a, 0 < x n) → 230 ≤ a

theorem cutoff (x : ℕ → ℝ) :
    onset230 x ↔ x 229 ≤ 0 ∧ (∀ j : ℕ, 0 < x (230+j)) := by
  constructor
  · rintro ⟨h,hl⟩
    refine ⟨?_, fun j => h _ (by omega)⟩
    by_contra! e
    have bad := hl 229 (by
      intro n hn
      by_cases he : n = 229
      · rw [he]; exact e
      · exact h _ (by omega))
    omega
  · rintro ⟨h,ht⟩
    refine ⟨?_, ?_⟩
    · intro n hn
      simpa only [Nat.add_sub_of_le hn] using ht (n-230)
    · intro a ha
      by_contra he
      exact (not_lt_of_ge h) (ha 229 (by omega))

theorem exact_test (x w c : ℕ → ℝ)
    (hw : ∀ j, 0 < w (230+j)) (hc : ∀ j, 0 < c (230+j))
    (hs : Summable (fun j => (w (230+j)*x (230+j)/c (230+j)-1)^2)) :
    onset230 x ↔ x 229 ≤ 0 ∧ ∃ p,
      Summable (cost (fun j => w (230+j)*x (230+j)/c (230+j)) p) ∧
      (∑' j, cost (fun j => w (230+j)*x (230+j)/c (230+j)) p j) < 1 := by
  rw [cutoff, ← complete _ hs]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  rw [lt_div_iff₀ (hc j), zero_mul, ← mul_pos_iff_of_pos_left (hw j)]

#print axioms loss_nonneg
#print axioms loss_cost
#print axioms loss_lt
#print axioms costs_small
#print axioms norm_decay
#print axioms complete
#print axioms cutoff
#print axioms exact_test
end Filter115.Onset
