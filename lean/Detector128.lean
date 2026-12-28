import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter
namespace Filter128.Detector

variable {a : ℕ → ℝ}
noncomputable def debit (a : ℕ → ℝ) (M : ℝ) (n i : ℕ) : ℝ :=
  (a i)^2 * ((1-(1+a i)/M)^2)^n

theorem compact_gap (hs : Summable fun i => (a i)^2) (hp : ∀ i, 0 < 1 + a i) :
    ∃ s : ℝ, 0 < s ∧ ∀ i, s ≤ 1 + a i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))
  have aux : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ ∀ i, i < k → t ≤ 1 + a i := by
    intro k
    induction k with
    | zero => exact ⟨1, one_pos,fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨t,h,ht⟩ := ih
      refine ⟨min t (1+a k), lt_min h (hp k), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl | rfl
      · exact (min_le_left _ _).trans (ht i hl)
      exact min_le_right _ _
  obtain ⟨t,ht,hu⟩ := aux N
  refine ⟨min t (1/2),lt_min ht (by norm_num),fun i => ?_⟩
  rcases lt_or_ge i N with h|h
  · exact (min_le_left _ _).trans (hu i h)
  apply (min_le_right _ _).trans
  have hd : (a i)^2 < 1/4 := hN i h
  nlinarith

theorem upper_bound (hs : Summable fun i => (a i)^2) (i : ℕ) :
    1+a i ≤ 2+∑' j, (a j)^2 := by
  nlinarith [hs.le_tsum i (fun _ _ => sq_nonneg _), sq_nonneg (a i-1/2)]

theorem rate (hs : Summable fun i => (a i)^2) {M s : ℝ} (hM : 0 < M)
    (hp : ∀ i, s ≤ 1+a i) (hu : ∀ i, 1+a i ≤ M) (n : ℕ) :
    Summable (debit a M n) ∧
      (∑' i, debit a M n i) ≤ (∑' i, (a i)^2) * ((1-s/M)^2)^n := by
  have h : ∀ i, debit a M n i ≤ (a i)^2*((1-s/M)^2)^n := by
    intro i
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply pow_le_pow_left₀ (sq_nonneg _) _ n
    have hi := sub_nonneg.mpr ((div_le_one hM).mpr (hu i))
    exact pow_le_pow_left₀ hi (sub_le_sub_left (div_le_div_of_nonneg_right (hp i) hM.le) _) 2
  have hk := hs.mul_right (((1-s/M)^2)^n)
  have hb := Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) _)) h hk
  exact ⟨hb,(hb.tsum_le_tsum h hk).trans_eq (tsum_mul_right)⟩

theorem test {M : ℝ} (hM : 0 < M) {n : ℕ} (hs : Summable (debit a M n))
    (h : (∑' i, debit a M n i) < 1) (i : ℕ) : 0 < 1+a i := by
  by_contra! hi
  have ht : 1 ≤ (1-(1+a i)/M)^2 := by
    have h0 := div_nonpos_of_nonpos_of_nonneg hi hM.le
    nlinarith
  have hj : 1 ≤ debit a M n i :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) (one_le_pow₀ ht)
  exact not_le.mpr h (hj.trans (hs.le_tsum i (fun _ _ =>
    mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) _))))

theorem automatic (hs : Summable fun i => (a i)^2) {M : ℝ} (hM : 0 < M)
    (hu : ∀ i, 1+a i ≤ M) :
    (∀ i, 0 < 1+a i) ↔ ∃ n, Summable (debit a M n) ∧ (∑' i, debit a M n i) < 1 := by
  constructor
  · intro h
    obtain ⟨s,h0,hp⟩ := compact_gap hs h
    have hj : 0 ≤ 1-s/M := sub_nonneg.mpr ((div_le_one hM).mpr ((hp 0).trans (hu 0)))
    have ht : (1-s/M)^2 < 1 := by nlinarith [div_pos h0 hM]
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) ht).const_mul
      (∑' i, (a i)^2)
    rw [mul_zero] at hl
    obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds zero_lt_one)).exists
    obtain ⟨hk,hb⟩ := rate hs hM hp hu n
    exact ⟨n,hk,hb.trans_lt hn⟩
  · rintro ⟨_,h1,h2⟩
    exact test hM h1 h2

#print axioms compact_gap
#print axioms upper_bound
#print axioms rate
#print axioms test
#print axioms automatic
end Filter128.Detector
