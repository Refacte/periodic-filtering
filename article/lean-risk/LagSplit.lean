import PoleMom
namespace Periodic.LagSplit
noncomputable section
open Finset PoleMom
set_option maxHeartbeats 1600000
variable {ι : Type*} [Fintype ι] {c r : ι → ℝ}
def slow (r : ι → ℝ) (s : ℝ) := univ.filter (fun i => s ≤ r i)
def mass (c r : ι → ℝ) (s : ℝ) (a : ℕ) := ∑ i ∈ slow r s, w c r a i

variable (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i)
include hc hr

theorem low (s : ℝ) (a : ℕ) :
    s * mass c r s a ≤ m c r (a+1) := by
  unfold mass m
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := slow r s)
    (subset_univ _) (fun i _ _ => nonneg hc hr (a+1) i))
  refine sum_le_sum fun i hi => ?_
  have e := mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 (nonneg hc hr a i)
  unfold w at *
  rw [pow_succ]
  linarith only [e]

theorem high {s : ℝ} (hs : 0 < s) (b : ℕ) :
    m c r (b+1) - mass c r s (b+1) ≤ s * m c r b := by
  unfold mass slow m
  rw [mul_sum,sub_le_iff_le_add, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := nonneg hc hr b i
  split
  · linarith [mul_nonneg hs.le h]
  · have k := mul_le_mul_of_nonneg_right (le_of_not_ge (by assumption : ¬ s ≤ r i)) h
    unfold w at *
    rw [pow_succ]
    linarith only [k]

theorem split {a b : ℕ} (hm : ∀ j, 0 < m c r j)
    (gap : 30 * R c r (b+1) < R c r (a+1)) :
    ∃ s : ℝ, 0 < s ∧ 6*mass c r s a < m c r a ∧
    4*m c r (b+1) ≤ 5*mass c r s (b+1) := by
  let s := m c r (b+1) / (5*m c r b)
  have pos : 0 < s := div_pos (hm _) (by linarith [hm b])
  have e : s*(5*m c r b) = m c r (b+1) := div_mul_cancel₀ _ (by linarith [hm b])
  refine ⟨s,pos,?_,by linarith only [high hc hr pos b,e]⟩
  simp only [R,Nat.add_sub_cancel,mul_div_assoc'] at gap
  have g := (div_lt_div_iff₀ (hm (b+1)) (hm (a+1))).mp gap
  have u := low hc hr s a
  apply (mul_lt_mul_iff_right₀ (hm (b+1))).mp
  linarith only [g,mul_le_mul_of_nonneg_left u (hm b).le,
    congrArg (fun z => z * mass c r s a) e]

#print axioms low
#print axioms high
#print axioms split
end
end Periodic.LagSplit
