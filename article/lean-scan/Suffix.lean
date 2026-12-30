import Endpoint

/-! When do suffix constraints give the same sharp endpoint?
Widening a corridor and lowering just its terminal baseline encodes all
suffix constraints. This preserves the contact test exactly when an
upper bend is unnecessary. -/

open Finset Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 2000000

def Suffix (r b : Path) (B : ℝ) (m : ℕ) (η : Path) : Prop :=
  ∀ i < m, ∑ j ∈ Ico i m, debit r η j ≤ B + ∑ j ∈ Ico i m, b j

def Falling (T Y : Path) (m : ℕ) : Prop :=
  ∀ i, i+1 < m → inc Y (i+1)/T (i+1) ≤ inc Y i/T i

theorem falling_of_rates {T b Y : Path} {B : ℝ} {m : ℕ}
    (ht : ∀ i < m, 0 < T i)
    (p : Polygon T (total b) B m Y)
    (rates : ∀ i, i+1 < m → b (i+1)/T (i+1) ≤ b i/T i) :
    Falling T Y m := by
  intro i hi
  apply le_of_not_gt
  intro s
  have e := (p.bends i hi).1 s
  have hu := p.upper i (by omega)
  have hv := p.upper (i+2) hi
  have a := inc_total b i
  have d := inc_total b (i+1)
  have u : b i ≤ inc Y i := by unfold inc at *; linarith
  have v : inc Y (i+1) ≤ b (i+1) := by unfold inc at *; linarith
  exact s.not_ge ((div_le_div_of_nonneg_right v (ht _ hi).le).trans
    ((rates i hi).trans (div_le_div_of_nonneg_right u (ht i (by omega)).le)))

theorem suffix_le (q : Path) (z : ℝ)
    {r b Y η : Path} {B : ℝ} {m : ℕ} (hm : 0 < m)
    (hr : ∀ i < m, 0 < r i ∧ r i < 1)
    (hb : ∀ i < m, 0 ≤ b i)
    (p : Polygon (width r) (total b) B m Y)
    (fall : Falling (width r) Y m) (a : Suffix r b B m η) :
    endpoint r q z m Y ≤ state r q η z m := by
  let S : Path := fun i => if i=m then 0 else total b i
  let D := total b m + B
  have h0 : Y 0 = S 0 := by simpa [S,hm.ne] using p.start
  have hm' : Y m = S m+D := by simpa [S,D] using p.finish
  have bends : contact (width r) S Y D m := by
    intro i hi
    constructor
    · intro s; exact False.elim (s.not_ge (fall _ hi))
    · intro s; simpa [S,hi.ne] using (p.bends i hi).2 s
  have pos : ∀ i < m, 0 ≤ debit r η i :=
    fun i h => div_nonneg (sq_nonneg _) (span_pos (hr _ h)).le
  have paid : ∀ i < m,
      total (debit r η) m - total (debit r η) i ≤ D - total b i := by
    intro i hi
    have w := a i hi
    rw [sum_Ico_eq_sub _ hi.le,sum_Ico_eq_sub _ hi.le] at w
    unfold D total
    linarith
  have cap : total (debit r η) m ≤ D := by simpa [total] using paid 0 hm
  have sub : intervals (total (debit r η)) S D m := by
    intro i j hij hj
    by_cases t : i=m
    · have d : 0 ≤ D := by
        have u := monotone_total pos hm.le le_rfl
        have u0 : total (debit r η) 0 = 0 := by simp [total]
        linarith
      have k : j=m := by omega
      rw [t,k]
      linarith
    have w := paid i (by omega)
    have v := monotone_total pos hj le_rfl
    have u : 0 ≤ S j := by
      unfold S
      split
      · exact le_rfl
      · simpa [total] using monotone_total hb (Nat.zero_le j) hj
    rw [show S i = total b i by simp [S,t]]
    linarith
  have hcost : ∀ i < m, 0 ≤ inc (total (debit r η)) i := by
    intro i hi
    rw [inc_total]
    exact pos i hi
  have h := optimal (width_pos hr) bends hcost p.forward sub h0 hm'
  rw [path_value (width_pos hr),path_value (width_pos hr)] at h
  unfold endpoint
  rw [unroll q η z hr,sub_eq_add_neg,← mul_neg]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (gainAt_pos hr le_rfl).le
  apply le_trans (neg_le_neg h)
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro i hi
  have v := mem_range.mp hi
  rw [inc_total,slot hr v,← neg_div]
  apply div_le_div_of_nonneg_right _ (gainAt_pos hr (Nat.succ_le_of_lt v)).le
  exact neg_le.mp (le_max_left _ _)

/-- Equality of the two optima in Theorem 375, without the algorithmic claim. -/
theorem exact_suffix (r b q : Path) (B z : ℝ) (n m : ℕ)
    (hm : 0 < m) (hmn : m ≤ n)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1)
    (hb : ∀ i < n, 0 ≤ b i) (hB : 0 ≤ B)
    (rates : ∀ i, i+1 < m → b (i+1)/width r (i+1) ≤ b i/width r i) :
    ∃ Y, Polygon (width r) (total b) B m Y ∧
      Admissible r b B n (active Y r m) ∧
      (∀ η, Suffix r b B m η → state r q (active Y r m) z m ≤ state r q η z m) := by
  have g : ∀ i < m, 0 < r i ∧ r i < 1 := fun i h => hr i (h.trans_le hmn)
  obtain ⟨Y,p,_,a,e,_⟩ := two_walls r b q B z n m hm hmn hr hb hB
  refine ⟨Y,p,a,fun _ v => ?_⟩
  rw [e]
  exact suffix_le q z hm g (fun i h => hb i (h.trans_le hmn)) p
    (falling_of_rates (width_pos g) p rates) v

/-- The worst state over all endpoints and all admissible errors is attained
at a contact polygon for a particular endpoint. No runtime claim is used. -/
theorem worst (r b q : Path) (B z : ℝ) (n : ℕ) (hn : 0 < n)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1)
    (hb : ∀ i < n, 0 ≤ b i) (hB : 0 ≤ B) :
    ∃ m ∈ Icc 1 n, ∃ Y, Polygon (width r) (total b) B m Y ∧
      Admissible r b B n (active Y r m) ∧
      state r q (active Y r m) z m = endpoint r q z m Y ∧
      ∀ j ∈ Icc 1 n, ∀ η, Admissible r b B n η →
        state r q (active Y r m) z m ≤ state r q η z j := by
  have all (j : ℕ) : ∃ Y, j ∈ Icc 1 n →
      Polygon (width r) (total b) B j Y ∧
      Admissible r b B n (active Y r j) ∧
      state r q (active Y r j) z j = endpoint r q z j Y ∧
      (∀ η, Admissible r b B n η → endpoint r q z j Y ≤ state r q η z j) := by
    by_cases h : j ∈ Icc 1 n
    · obtain ⟨Y,p,_,a,e,l⟩ := two_walls r b q B z n j
        (mem_Icc.mp h).1 (mem_Icc.mp h).2 hr hb hB
      exact ⟨Y, fun _ => ⟨p,a,e,l⟩⟩
    exact ⟨0,fun t => (h t).elim⟩
  let Y := fun j => Classical.choose (all j)
  have info := fun j => Classical.choose_spec (all j)
  have ne : (Icc 1 n).Nonempty := ⟨n,mem_Icc.mpr ⟨hn,le_rfl⟩⟩
  obtain ⟨m,hm,h⟩ := exists_min_image (Icc 1 n) (fun j => endpoint r q z j (Y j)) ne
  obtain ⟨p,a,e,_⟩ := info m hm
  refine ⟨m,hm,Y m,p,a,e,?_⟩
  intro j hj η c
  exact e.le.trans ((h j hj).trans ((info j hj).2.2.2 η c))

#print axioms falling_of_rates
#print axioms suffix_le
#print axioms exact_suffix
#print axioms worst
end
end Periodic.Corridor
