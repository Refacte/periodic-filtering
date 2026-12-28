import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Finset
namespace Filter128.Angular

def finite (b : ℕ → ℝ) : Prop := ∃ N, ∀ i ≥ N, b i = 0
def cost (a b : ℕ → ℝ) (i : ℕ) : ℝ := ((1+a i)*(1+b i)^2-1)^2
noncomputable def lost (a : ℕ → ℝ) (i : ℕ) : ℝ := if 1+a i ≤ 0 then 1 else 0
def energies (a : ℕ → ℝ) : Set ℝ := {x | ∃ b, finite b ∧ x = ∑' i, cost a b i}

variable {a b : ℕ → ℝ}

theorem individual (a b : ℕ → ℝ) (i : ℕ) : lost a i ≤ cost a b i := by
  unfold lost cost
  split
  · rename_i h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (1+b i))]
  exact sq_nonneg _

theorem match_zero (a b : ℕ → ℝ) (i : ℕ) (h : b i = 0) : cost a b i = (a i)^2 := by
  simp [cost,h]

theorem stable (hs : Summable fun i => (a i)^2) (hf : finite b) : Summable (cost a b) := by
  obtain ⟨N,h⟩ := hf
  apply (summable_nat_add_iff N).mp
  refine ((summable_nat_add_iff N).mpr hs).congr ?_
  intro i
  exact (match_zero _ _ _ (h _ (Nat.le_add_left _ _))).symm

theorem nonneg (a : ℕ → ℝ) (i : ℕ) : 0 ≤ lost a i := by unfold lost; split <;> norm_num

theorem countable_loss (hs : Summable fun i => (a i)^2) : Summable (lost a) := by
  apply Summable.of_nonneg_of_le (nonneg a) _ hs
  intro i
  rw [← match_zero a (fun _ => 0) i rfl]
  exact individual _ _ _

noncomputable def optimize (x : ℝ) : ℝ := 1 / Real.sqrt (1+x) - 1

theorem optimal (x : ℝ) :
    ((1+x)*(1+optimize x)^2-1)^2 = if 1+x ≤ 0 then 1 else 0 := by
  unfold optimize
  rw [show 1 + (1 / Real.sqrt (1 + x) - 1) = 1 / Real.sqrt (1+x) by ring,div_pow,one_pow]
  split
  · rename_i h
    simp [Real.sqrt_eq_zero_of_nonpos h]
  · rename_i h
    have hx := lt_of_not_ge h
    rw [Real.sq_sqrt hx.le,mul_one_div_cancel hx.ne']
    norm_num

theorem infimum (hs : Summable fun i => (a i)^2) :
    IsGLB (energies a) (∑' i, lost a i) := by
  have hl := countable_loss hs
  constructor
  · rintro _ ⟨b,hf,rfl⟩
    exact hl.tsum_le_tsum (individual a b) (stable hs hf)
  · intro x hx
    by_contra! h
    obtain ⟨n,hn⟩ := ((tendsto_sum_nat_add (fun i => (a i)^2)).eventually
      (gt_mem_nhds (sub_pos.mpr h))).exists
    let b (i : ℕ) := if i < n then optimize (a i) else 0
    have hf : finite b := ⟨n,fun i hi => if_neg (not_lt.mpr hi)⟩
    have hp : (∑ i ∈ range n, cost a b i) = ∑ i ∈ range n, lost a i := by
      apply sum_congr rfl
      intro i hi
      simp only [cost,b,if_pos (mem_range.mp hi),optimal,lost]
    have ht : (fun i => cost a b (i+n)) = fun i => (a (i+n))^2 := by
      funext i
      exact match_zero a b _ (if_neg (not_lt.mpr (Nat.le_add_left _ _)))
    have hc : x ≤ ∑' i, cost a b i := hx ⟨b,hf,rfl⟩
    rw [← (stable hs hf).sum_add_tsum_nat_add n,hp,ht] at hc
    have hm := hl.sum_le_tsum (range n) (fun i _ => nonneg a i)
    change (∑' i, (a (i+n))^2) < x - ∑' i, lost a i at hn
    linarith

theorem certify (hs : Summable fun i => (a i)^2) :
    (∀ i, 0 < 1 + a i) ↔ ∃ b, finite b ∧ (∑' i, cost a b i) < 1 := by
  constructor
  · intro h
    by_contra! hn
    have hl : (1:ℝ) ∈ lowerBounds (energies a) := by
      rintro _ ⟨b,hf,rfl⟩
      exact hn b hf
    have hk := (infimum hs).2 hl
    have hz : lost a = fun _ => 0 := funext fun i => if_neg (not_le.mpr (h i))
    simp [hz] at hk
    linarith
  · rintro ⟨b,hf,hb⟩ i
    by_contra! h
    have h1 := individual a b i
    rw [lost,if_pos h] at h1
    exact not_le.mpr hb (h1.trans ((stable hs hf).le_tsum i (fun _ _ => sq_nonneg _)))

#print axioms individual
#print axioms match_zero
#print axioms stable
#print axioms nonneg
#print axioms countable_loss
#print axioms optimal
#print axioms infimum
#print axioms certify
end Filter128.Angular
