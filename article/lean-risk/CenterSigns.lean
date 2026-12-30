import CenterFloor
import ArcCost

namespace Periodic.CenterSigns
noncomputable section
open Set MeasureTheory ClipChord CenterFloor ArcCost Frame
open scoped symmDiff
set_option maxHeartbeats 2100000

variable {Y D W X F V : ℝ → ℝ} {P l r a b t : ℝ}

theorem existsSupport (c : Continuous Y) : ∃ l r, Support Y l r := by
  by_cases nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ Y x
  · obtain ⟨z,p⟩ := emptySupport c nn
    exact ⟨z,z,p⟩
  push Not at nn
  obtain ⟨x,h,neg⟩ := nn
  have m : ∃ i ∈ Icc 0 x, Y i ≤ 0 ∧ (0 < i → Y i = 0) := by
    rcases le_total (Y 0) 0 with u|u
    · exact ⟨0,⟨le_rfl,h.1⟩,u,fun p => (lt_irrefl _ p).elim⟩
    obtain ⟨z,k,p⟩ := intermediate_value_Icc' h.1 c.continuousOn
      (show (0:ℝ) ∈ Icc (Y x) (Y 0) from ⟨neg.le,u⟩)
    exact ⟨z,k,p.le,fun _ => p⟩
  have n : ∃ j ∈ Icc x 1, Y j ≤ 0 ∧ (j < 1 → Y j = 0) := by
    rcases le_total (Y 1) 0 with u|u
    · exact ⟨1,⟨h.2,le_rfl⟩,u,fun p => (lt_irrefl _ p).elim⟩
    obtain ⟨z,k,p⟩ := intermediate_value_Icc h.2 c.continuousOn
      (show (0:ℝ) ∈ Icc (Y x) (Y 1) from ⟨neg.le,u⟩)
    exact ⟨z,k,p.le,fun _ => p⟩
  obtain ⟨i,hi,lo,cutL⟩ := m
  obtain ⟨j,hj,up,cutR⟩ := n
  refine ⟨i,j,Or.inl ⟨hi.1,hj.2,?_,lo,up,cutL,cutR⟩⟩
  by_contra! bad
  have xi : x = i := le_antisymm (hj.1.trans bad) hi.2
  have xj : x = j := le_antisymm hj.1 (bad.trans hi.2)
  rcases lt_or_ge 0 x with v|v
  · exact neg.ne (xi.symm ▸ cutL (by linarith))
  · exact neg.ne (xj.symm ▸ cutR (by linarith))

theorem negative (c : Local.Cell Y D W) (hp : 0 < P)
    (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t) (s : Support Y l r)
    (ht : t ∈ Icc (0:ℝ) 1) (m : t ≠ l) (n : t ≠ r) :
    Y t < 0 ↔ t ∈ Icc l r := by
  rcases s with h|⟨rfl,_,u,k⟩
  · have cv : ConvexOn ℝ (Icc (0:ℝ) 1) Y := by
      have f := ClipChord.convex c (P:=0) (fun x z => hp.le.trans (p x z)) l r
      simpa [quad] using f
    constructor
    · intro u
      by_contra fail
      have ext : t < l ∨ r < t := by
        rcases lt_or_ge t l with j|j
        · exact Or.inl j
        exact Or.inr (not_le.mp fun e => fail ⟨j,e⟩)
      exact u.not_ge (outside h cv ht ext)
    · intro u
      have g := ClipChord.comparison c p h ht
      have i : 0 < |t-l| := abs_pos.mpr (sub_ne_zero.mpr m)
      have j : 0 < |t-r| := abs_pos.mpr (sub_ne_zero.mpr n)
      rw [abs_of_nonpos (inside h cv u)] at g
      exact neg_pos.mp ((show 0 < P/2*(|t-l| * |t-r|) by positivity).trans_le g)
  · exact iff_of_false (not_lt.mpr (u.trans (k _ ht)))
      (fun a => m (le_antisymm a.2 a.1))

theorem matchSet (c : Local.Cell Y D W) (d : Local.Cell X F V) (hp : 0 < P)
    (p : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t) (q : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ V t)
    (s : Support Y l r) (h : Support X a b) :
    mismatch Y X =ᵐ[volume] Icc l r ∆ Icc a b := by
  filter_upwards [volume.ae_ne l,volume.ae_ne r,volume.ae_ne a,volume.ae_ne b] with t hl hr ha hb
  change (t ∈ mismatch Y X) = (t ∈ Icc l r ∆ Icc a b)
  apply propext
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · have i := negative c hp p s ht hl hr
    have j := negative d hp q h ht ha hb
    simp only [mismatch,mem_inter_iff,mem_setOf_eq,ht,true_and,sg,mem_symmDiff,← i,← j]
    by_cases v : Y t < 0 <;> by_cases w : X t < 0 <;> norm_num [v,w]
  · obtain ⟨u,_,v⟩ := CenterFloor.order s
    obtain ⟨k,_,j⟩ := CenterFloor.order h
    apply iff_of_false (fun x => ht x.1)
    rintro (e|e)
    · exact ht ⟨u.trans e.1.1,e.1.2.trans v⟩
    · exact ht ⟨k.trans e.1.1,e.1.2.trans j⟩

#print axioms existsSupport
#print axioms negative
#print axioms matchSet
end
end Periodic.CenterSigns
