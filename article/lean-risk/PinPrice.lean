import OrderRule

namespace Periodic.PinPrice
noncomputable section
open Horizon Grid
variable {p g : ℝ → ℝ} {A d V : ℝ} {R : Path → ℝ} {k : ℕ}

def test (g : ℝ → ℝ) (A : ℝ) (k : ℕ) (j : ℕ) : ℝ :=
  if j = k then min (g k + 2*A) 0 else 0

/-- An isolated plateau contact supplies a single necessary comparison. -/
theorem force (hp : Anchor.Normal p) (hA : 0 ≤ A) (hg : Bowl.admissible d g)
    (ht : Horizon.target p g = value p (1/16)) (hk : ∀ j : ℕ, j ≠ k → g j = 0)
    (hr : Reversal.valid p A R V) :
    2*(A + value p (1/16) - V) ≤ R (test g A k) - R (-test g A k) := by
  have hu : Bowl.admissible (max d (2*A)) g := by
    refine ⟨hg.1,hg.2.1,fun i => ⟨?_,(hg.2.2 i).2⟩⟩
    exact (neg_le_neg (le_max_left d (2*A))).trans (hg.2.2 i).1
  have he : Reversal.low g A = test g A k := by
    ext j
    unfold Reversal.low test
    split
    · subst j; rfl
    · rename_i hj
      rw [hk j hj,min_eq_right (by linarith)]
  have hb := Reversal.pair hp.toDensity hp.one hA (le_max_right d (2*A)) hr hu
  rwa [he,ht] at hb

def possible (p g : ℝ → ℝ) (A : ℝ) (k : ℕ) : Set ℝ :=
  {V | ∃ R : Path → ℝ, R (test g A k) ≤ R (-test g A k) ∧ Reversal.valid p A R V}

/-- The exact minimax price of keeping just that comparison in order. -/
theorem price (hp : Anchor.Normal p) (hA : 0 ≤ A) (hg : Bowl.admissible d g)
    (ht : Horizon.target p g = value p (1/16)) (hk : ∀ j : ℕ, j ≠ k → g j = 0) :
    IsLeast (possible p g A k) (A + value p (1/16)) := by
  obtain ⟨R,hm,hr⟩ := (OrderRule.minimax hp hA).1
  have h : test g A k ≤ - test g A k := by
    intro j
    rw [Pi.neg_apply]
    have h0 : test g A k j ≤ 0 := by
      unfold test
      split
      · exact min_le_right _ _
      · exact le_rfl
    exact h0.trans (neg_nonneg.mpr h0)
  refine ⟨⟨R,hm h,hr⟩,?_⟩
  rintro v ⟨S,he,hs⟩
  linarith only [force hp hA hg ht hk hs,he]

/-- Backward two-step comparison on positive heights normalized by the
outgoing cell moment, including a possibly large initial ratio. -/
theorem barrier (x : ℕ → ℝ) (h1 : x 1 ≤ 5/2)
    (h : ∀ j, 2 ≤ j → x j ≤ 0.765 ∨
      (3 ≤ j ∧ x j ≤ 0.765 + 0.0057375 * x (j-2))) :
    ∀ j, 2 ≤ j → x j < 0.91 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rcases h j hj with hu|⟨hj',hu⟩
    · linarith
    have hz : x (j-2) ≤ 5/2 := by
      by_cases e : j-2 = 1
      · rwa [e]
      · linarith [ih (j-2) (by omega) (by omega)]
    linarith

#print axioms force
#print axioms price
#print axioms barrier
end
end Periodic.PinPrice
