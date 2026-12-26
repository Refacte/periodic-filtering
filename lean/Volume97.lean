import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Finset
namespace Filter97.Volume97
set_option maxHeartbeats 1600000

theorem totalLoss (M j L b : ℝ) (hb : 0 ≤ b)
    (h : L ≤ j*M^2 + b) :
    L/4 ≤ b/2 + M/2 * (M/2*j) := by linarith

theorem lostRanks (M j : ℕ) (s : Finset ℕ)
    (h : #((range M) \ s) = j) {k p : ℕ}
    (hp : #(s ∩ range p) = k) (hk : M ≤ k) :
    k+j ≤ p := by
  have h1 : k ≤ p := by
    rw [← hp]
    exact (card_le_card inter_subset_right).trans_eq (card_range p)
  have hs : (range M \ s) ⊆ (range p \ s) := by
    intro i hi
    obtain ⟨hl,hr⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨range_mono (hk.trans h1) hl, hr⟩
  have h2 := card_le_card hs
  rw [h, card_sdiff, hp, card_range] at h2
  omega

theorem suffixCost {ι : Type*} [Fintype ι] (n w : ι → ℝ) (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hn : ∀ i, u ≤ n i) (hw : ∀ i, v ≤ w i) :
    (Fintype.card ι : ℝ)*(u*v) ≤ ∑ i, n i * w i := by
  have h : (∑ _i : ι, u*v) ≤ ∑ i, n i*w i :=
    sum_le_sum fun i _ => mul_le_mul (hn i) (hw i) hv (hu.trans (hn i))
  simpa using h

theorem volumeSqueeze (V R T C a : ℝ)
    (lo : -T-R ≤ V) (hi : V ≤ -T+C-a) : a ≤ C+R := by linarith

theorem finiteDensity {ι : Type*} [Fintype ι] (S : Finset ι) (u : ι → ℝ)
    (t : ℝ) (h : ∀ i, 0 ≤ u i) (hs : ∀ i ∈ S, t ≤ u i) :
    S.card*t ≤ ∑ i, u i := by
  calc
    _ = ∑ _i ∈ S, t := by simp
    _ ≤ ∑ i ∈ S, u i := sum_le_sum hs
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => h i)

theorem rateNecessity (P H T E : ℝ) (h₁ : P ≤ 2*H+E) (h₂ : 2*H ≤ P+E)
    (h : |P-2*T| ≤ E) : |H-T| ≤ E := by
  obtain ⟨l,r⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

#print axioms totalLoss
#print axioms lostRanks
#print axioms suffixCost
#print axioms volumeSqueeze
#print axioms finiteDensity
#print axioms rateNecessity

end Filter97.Volume97
end
