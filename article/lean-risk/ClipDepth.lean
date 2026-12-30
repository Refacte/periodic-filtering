import Grid

namespace Periodic.ClipDepth
noncomputable section
open Grid
set_option maxHeartbeats 500000

/-- At a single depressed integer sample, the two signs are positive
on outer pieces of lengths a and b. The hypotheses encode stationarity
at the depressed knot and the half-unit slope bounds at the adjacent
upper contacts. A wholly negative adjacent cell belongs in the
second-difference case and needs no contact slope estimate. -/
theorem isolated {a b d : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (h : 2*d = a^2 + b^2 - 1) (hl : d ≤ (1-a)^2) (hr : d ≤ (1-b)^2) :
    d ≤ 1/16 := by
  by_contra! h'
  have ua : a ≤ 3/4 := by
    by_contra! h''
    have := mul_nonneg (sub_nonneg.mpr h''.le) (sub_nonneg.mpr ha.2)
    linarith only [hl,h',h'',this]
  have ub : b ≤ 3/4 := by
    by_contra! h''
    have := mul_nonneg (sub_nonneg.mpr h''.le) (sub_nonneg.mpr hb.2)
    linarith only [hr,h',h'',this]
  linarith only [h,h',pow_le_pow_left₀ ha.1 ua 2,pow_le_pow_left₀ hb.1 ub 2]

/-- An integer contact test. Either one adjacent cell has entirely
negative sign, hence the second difference is nonpositive, or the
isolated contact calculation applies. -/
def test (z : Path) (i : ℕ) : Prop :=
  z (i-1) + z (i+1) ≤ 2 * z i ∨
    ∃ a ∈ Set.Icc (0:ℝ) 1, ∃ b ∈ Set.Icc (0:ℝ) 1,
      2 * (-z i) = a^2 + b^2 - 1 ∧ -z i ≤ (1-a)^2 ∧ -z i ≤ (1-b)^2

theorem slope (z : Path) (N : ℕ) (h : ∀ i : ℕ, 0 < i → i < N → z i < 0 → test z i)
    (he : 0 ≤ z N) (i : ℕ) (hi : i ≤ N) (hn : z i < -(1/16:ℝ)) (hp : 0 < i) :
    z (i-1) ≤ z i := by
  induction hi using Nat.decreasingInduction with
  | self => linarith
  | of_succ i hi ih =>
    rcases h i hp hi (by linarith) with hc | ⟨a,ha,b,hb,h',hl,hr⟩
    · by_contra! hv
      have hm := ih (by linarith) (by omega)
      rw [Nat.add_sub_cancel] at hm
      linarith
    · linarith only [isolated ha hb h' hl hr,hn]

theorem clip (z : Path) (N : ℕ) (h : ∀ i : ℕ, 0 < i → i < N → z i < 0 → test z i)
    (hs : 0 ≤ z 0) (he : 0 ≤ z N) (i : ℕ) (hi : i ≤ N) :
    -(1/16:ℝ) ≤ z i := by
  induction i with
  | zero => linarith
  | succ i ih =>
    by_contra! hv
    have hm := slope z N h he (i+1) hi hv (by omega)
    rw [Nat.add_sub_cancel] at hm
    linarith only [ih (by omega),hm,hv]

#print axioms isolated
#print axioms slope
#print axioms clip
end
end Periodic.ClipDepth
