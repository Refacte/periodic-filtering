import FiniteDual

namespace Periodic.AllWidths
noncomputable section
open Grid Quartic Realization Certified Objective Infimum
set_option maxHeartbeats 1500000
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k B : ℕ} {D : ℝ}

theorem target (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hD : 0 ≤ D) :
    let f := Hat.recent s a l k
    ∃ x, admits (5*k) x ∧
      J f x D = optimum f (admits (5*k)) D ∧
      optimum f (admits (5*k)) (min D (1/8)) = optimum f (admits (5*k)) D ∧
      optimum f (admits (5*k)) D = FiniteDual.optimum f (5*k) D := by
  obtain ⟨hc,hs,hp⟩ := Cutoff.recent ha hl hn hk
  obtain ⟨x,hx,h⟩ := FiniteDual.kernel (N:=5*k) (by omega) hc hp hs hD
  obtain ⟨eq,e⟩ := h D (min_le_left _ _) le_rfl
  have v := h (min D (1/8)) (min_le_min le_rfl (by norm_num)) (min_le_left _ _)
  exact ⟨x,hx,e.trans eq.symm,v.1.trans eq.symm,eq⟩

/-- Both the prefix and the full kernel cost use the actual noise width.
The prefix infimum equals a maximum over differentiable signals. -/
theorem comparison (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hB : 8*k ≤ B)
    (hD : 0 ≤ D) (x : Path) (hx : admits (5*k) x) :
    let R := optimum (Hat.profile s a l) full D
    let f := Hat.recent s a l k
    let e := J f x D - optimum f (admits (5*k)) D
    realized s a l k B x ∧ 0 < R ∧ 0 ≤ e ∧
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      16426902868879469541382521330826864370 * (R/(k:ℝ)^4 + e) := by
  obtain ⟨_,_,_,hc,_⟩ := target ha hl hn hk hD
  refine ⟨admissible s a l ha hl hn hk hB hx.1 hx.2,pos ha hl hn hD,?_,
    true_width ha hl (nontrivial_bank ha hn) hk hD x hx hc⟩
  have t : optimum (Hat.recent s a l k) (admits (5*k)) (min D (1/8)) =
      cut (Theory.book ha hl true hk D) k :=
    translate ha hl true hk D (fun _ hg => Exhaustion.finite hg)
  rw [hc] at t
  exact sub_nonneg.mpr (t.trans_le (excess ha hl hk hD x hx))

/-- An exact prefix minimizer exists, so the coefficient on R/k^4 is
the same one as for arbitrary trials. -/
theorem exact_filter (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hB : 8*k ≤ B)
    (hD : 0 ≤ D) :
    let R := optimum (Hat.profile s a l) full D
    let f := Hat.recent s a l k
    ∃ x, admits (5*k) x ∧ J f x D = optimum f (admits (5*k)) D ∧
      realized s a l k B x ∧ 0 < R ∧
      0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      16426902868879469541382521330826864370 * R / (k:ℝ)^4 := by
  obtain ⟨x,hx,eq,_⟩ := target ha hl hn hk hD
  obtain ⟨hb,hr,_,lo,hi⟩ := comparison ha hl hn hk hB hD x hx
  refine ⟨x,hx,eq,hb,hr,lo,?_⟩
  rw [eq,sub_self,add_zero,← mul_div_assoc] at hi
  exact hi

#print axioms target
#print axioms comparison
#print axioms exact_filter
end
end Periodic.AllWidths
