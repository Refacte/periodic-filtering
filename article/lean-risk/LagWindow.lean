import LagSplit
namespace Periodic.LagWindow
noncomputable section
open Finset PoleMom LagSplit
set_option maxHeartbeats 2100000
variable {ι : Type*} [Fintype ι] {c r : ι → ℝ}
variable (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i)
include hc hr

theorem monotone (s : ℝ) (a : ℕ) :
    s*mass c r s a ≤ mass c r s (a+1) ∧
    m c r (a+1) - mass c r s (a+1) ≤ s*(m c r a - mass c r s a) := by
  constructor
  · unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have e := mul_le_mul_of_nonneg_right (mem_filter.mp hi).2 (nonneg hc hr a i)
    unfold w at *
    rw [pow_succ]
    linarith only [e]
  · unfold mass slow m
    rw [sum_filter,sum_filter,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    split
    · simp
    · have h := mul_le_mul_of_nonneg_right (le_of_not_ge (by assumption : ¬ s ≤ r i))
        (nonneg hc hr a i)
      unfold w at *
      rw [pow_succ]
      linarith only [h]

theorem stays {s : ℝ} (hs : 0 < s) {a b : ℕ} (h : a ≤ b)
    {C : ℝ} (hc' : 0 ≤ C) (hm : m c r a ≤ (1+C)*mass c r s a) :
    m c r b ≤ (1+C)*mass c r s b := by
  induction b,h using Nat.le_induction with
  | base => exact hm
  | succ b _ ih =>
    obtain ⟨x,y⟩ := monotone hc hr s b
    linarith only [mul_le_mul_of_nonneg_left ih hs.le,mul_le_mul_of_nonneg_left x hc',y]

def Cut (c r : ι → ℝ) (s : ℝ) (t : ℕ) :=
  2*m c r t < 5*mass c r s t ∧ (0 < t → 5*mass c r s (t-1) < 3*m c r (t-1))

theorem cover (hm : ∀ j, 0 < m c r j) {i : ℕ} (hi : 2 ≤ i)
    (h : 30*R c r (i+1) < R c r (max 1 (i-2))) :
    ∃ s : ℝ, 0 < s ∧ (∃ j, s ≤ r j) ∧ (∃ j, r j < s) ∧
    ∀ t, Cut c r s t → 0 < t ∧ t ≤ i+1 ∧ i ≤ t+2 := by
  rw [show max 1 (i-2) = i-3+1 by omega] at h
  obtain ⟨s,hs,h₀,h₁⟩ := LagSplit.split hc hr hm h
  refine ⟨s,hs,?_,?_,?_⟩
  · by_contra! ne
    have e : slow r s = ∅ := by ext j; simp [slow,ne j]
    unfold mass at h₁
    rw [e,sum_empty] at h₁
    linarith only [h₁,hm (i+1)]
  · by_contra! all
    have e : slow r s = univ := by ext j; simp [slow,all j]
    have v : mass c r s (i-3) = m c r (i-3) := by unfold mass;rw [e];rfl
    linarith only [v,h₀,hm (i-3)]
  intro t g
  have hl : i-3 < t := by
    by_contra! u
    have j := stays hc hr hs u (by norm_num : (0:ℝ) ≤ 3/2) (by linarith only [g.1])
    linarith only [h₀,j,hm (i-3)]
  refine ⟨by omega,?_,by omega⟩
  by_contra! he
  have j := stays hc hr hs (show i+1 ≤ t-1 by omega) (by norm_num : (0:ℝ) ≤ 1/4)
    (by linarith only [h₁])
  linarith only [j,g.2 (by omega),hm (t-1)]

#print axioms monotone
#print axioms stays
#print axioms cover
end
end Periodic.LagWindow
