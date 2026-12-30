import Objective

namespace Periodic.Certified
noncomputable section
open Grid Quartic Infimum Realization Objective
set_option maxHeartbeats 2000000

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k B : ℕ} {D : ℝ}

def realized (s : Finset ι) (a l : ι → ℝ) (k B : ℕ) (x : Path) : Prop :=
  (∀ u v : ℝ, HasSum (fun j => coeff s a l k x j * (u + v * (j:ℝ)))
    (u + v * ∑ i ∈ s, a i / l i / l i)) ∧
  Summable (fun j : ℕ => (1+(j:ℝ)^2)*|coeff s a l k x j|) ∧
  ∃ P : Polynomial ℝ, P.Monic ∧ P.natDegree = s.card ∧
    ∀ j > B, ∑ m ∈ Finset.range (P.natDegree+1),
      P.coeff m * coeff s a l k x (j+B*m) = 0

theorem nontrivial_bank (ha : ∀ i ∈ s, 0 ≤ a i)
    (hn : (∑ i ∈ s, a i/l i) = 1) : ∃ i ∈ s, 0 < a i := by
  by_contra! h
  have e : (∑ i ∈ s, a i/l i) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [le_antisymm (h i hi) (ha i hi),zero_div]
  linarith

theorem pos (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) :
    0 < optimum (Hat.profile s a l) full D := by
  have hk : 1 ≤ (1:ℕ) := le_rfl
  have h := (Objective.lower ha hl hk hD (fun _ => 0) ⟨rfl,fun _ _ => rfl⟩).1
  have e := positive_scale ha hl (nontrivial_bank ha hn)
  have r := scale_bound ha hl hk hD
  linarith only [h,e,r]

/-- Actual normalized taps, one recurrence, arbitrary prefix trial,
and both kernel infima taken at actual width. -/
theorem bounded (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hB : 8*k ≤ B)
    (hD : 0 ≤ D) (hu : D ≤ 1/8) (x : Path) (hx : admits (5*k) x) :
    let R := optimum (Hat.profile s a l) full D
    let f := Hat.recent s a l k
    let e := J f x D - optimum f (admits (5*k)) D
    realized s a l k B x ∧ 0 < R ∧ 0 ≤ e ∧
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      16426902868879469541382521330826864370 * (R/(k:ℝ)^4 + e) := by
  refine ⟨admissible s a l ha hl hn hk hB hx.1 hx.2,pos ha hl hn hD,?_,
    true_width ha hl (nontrivial_bank ha hn) hk hD x hx (by rw [min_eq_left hu])⟩
  have t : optimum (Hat.recent s a l k) (admits (5*k)) (min D (1/8)) =
      cut (Theory.book ha hl true hk D) k :=
    translate ha hl true hk D (fun _ hg => Exhaustion.finite hg)
  rw [min_eq_left hu] at t
  exact sub_nonneg.mpr (t.trans_le (excess ha hl hk hD x hx))

/-- An existential quartic comparison with no oracle or prescribed
trial. This uses the defining property of the finite infimum. -/
theorem exists_filter (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hB : 8*k ≤ B)
    (hD : 0 ≤ D) (hu : D ≤ 1/8) :
    let R := optimum (Hat.profile s a l) full D
    ∃ x, admits (5*k) x ∧ realized s a l k B x ∧
    0 ≤ Link.risk s a l k x D - R ∧ Link.risk s a l k x D - R ≤
      32853805737758939082765042661653728740 * R / (k:ℝ)^4 := by
  let R := optimum (Hat.profile s a l) full D
  let f := Hat.recent s a l k
  have hR : 0 < R := pos ha hl hn hD
  have hp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from hk)
  have hint : optimum f (admits (5*k)) D < optimum f (admits (5*k)) D + R / (k:ℝ)^4 :=
    lt_add_of_pos_right _ (by positivity)
  have ne : {t | ∃ x, admits (5*k) x ∧ J f x D = t}.Nonempty :=
    ⟨_,fun _ => 0,⟨rfl,fun _ _ => rfl⟩,rfl⟩
  obtain ⟨_,⟨x,hx,rfl⟩,hv⟩ := exists_lt_of_csInf_lt ne hint
  obtain ⟨hb,_,_,lo,hi⟩ := bounded ha hl hn hk hB hD hu x hx
  refine ⟨x,hx,hb,lo,hi.trans ?_⟩
  change 16426902868879469541382521330826864370 * (R/(k:ℝ)^4 +
    (J f x D - optimum f (admits (5*k)) D)) ≤
    32853805737758939082765042661653728740 * R / (k:ℝ)^4
  rw [mul_div_assoc]
  linarith only [hv]

#print axioms nontrivial_bank
#print axioms pos
#print axioms bounded
#print axioms exists_filter
end
end Periodic.Certified
