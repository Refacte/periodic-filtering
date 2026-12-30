import Variance
import Bank

open Periodic.Grid Periodic.Bank
namespace Periodic.Allowance
noncomputable section

variable {ι : Type*}

/-- Remainders at the cut, fast poles and terminal cells are paid from
the summable sequence e. The bulk term uses the actual slow subbank. -/
structure Majorant (s : Finset ι) (a l : ι → ℝ) (k : ℕ) (L M : ℝ) where
  r : Path
  pos : ∀ j, 0 ≤ r j
  t : Finset ι
  small : t ⊆ s
  w : Path
  u : Path
  hw : ∀ j ≥ k, 0 ≤ w j ∧ w j ≤ 1
  hu : ∀ j ≥ k, w j*(u j)^4 ≤ 35/(k:ℝ)^4
  e : Path
  eSum : Summable e
  eTotal : rest e k ≤ M*total s a l/(k:ℝ)^4
  dominate : ∀ j ≥ k, r j ≤ L*Variance.loss t a l w u j + e j

theorem allowance {s : Finset ι} {a l : ι → ℝ} {k : ℕ} {L M : ℝ}
    (g : Majorant s a l k L M) (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hk : 2 ≤ k) (hL : 0 ≤ L) :
    Summable g.r ∧ rest g.r k ≤ (3352*L+M)*total s a l/(k:ℝ)^4 := by
  obtain ⟨hs,hv⟩ := Variance.total g.t a l g.w g.u
    (fun i hi => ha i (g.small hi)) (fun i hi => hl i (g.small hi)) hk g.hw g.hu
  have ht : total g.t a l ≤ total s a l := by
    refine Finset.sum_le_sum_of_subset_of_nonneg g.small ?_
    intro i hi _
    exact div_nonneg (ha i hi) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hl i hi).le))
  have bound : ∀ i, g.r (i+k) ≤ L*Variance.loss g.t a l g.w g.u (i+k) + g.e (i+k) :=
    fun i => g.dominate _ (by omega)
  have hu := (hs.mul_left L).add (shift g.eSum k)
  have hr : Summable (fun i => g.r (i+k)) :=
    Summable.of_nonneg_of_le (fun _ => g.pos _) bound hu
  refine ⟨(summable_nat_add_iff k).1 hr,(hr.tsum_le_tsum bound hu).trans ?_⟩
  rw [(hs.mul_left L).tsum_add (shift g.eSum k),tsum_mul_left]
  have v := hv.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 3352)) (by positivity))
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left v hL) g.eTotal)
  exact le_of_eq (by ring)

#print axioms allowance
end
end Periodic.Allowance

