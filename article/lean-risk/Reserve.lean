import Setup

namespace Periodic.Reserve
noncomputable section
open Setup Bank Grid

variable {ι : Type*} {s t : Finset ι} {a l : ι → ℝ} {k j : ℕ} {b : Bool}

set_option maxHeartbeats 1000000

theorem wt_mem (b : Bool) (k j : ℕ) : 0 ≤ wt b k j ∧ wt b k j ≤ 1 := by
  cases b with
  | false => simp [wt,w]
  | true =>
    have g := Taper.cut_mem (((j:ℝ)-4*k)/k)
    exact ⟨sub_nonneg.mpr g.2,sub_le_self _ g.1⟩

theorem reciprocal (hk : 2 ≤ k) (b : Bool) (j : ℕ) :
    wt b k j * (u b k j)^4 ≤ 35/(k:ℝ)^4 := by
  cases b with
  | true =>
    simpa only [wt,u,w,ite_true,Variance.recent,Variance.width,Variance.recip,one_div] using
      Variance.cutoff_price hk j
  | false =>
    change 1 * (1/(k:ℝ))^4 ≤ 35/(k:ℝ)^4
    rw [one_mul,div_pow,one_pow]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem subtotal (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (ht : t ⊆ s) :
    total t a l ≤ total s a l := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ht ?_
  intro i hi _
  exact div_nonneg (ha i hi) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hl i hi).le))

theorem total_pos (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) : 0 ≤ total s a l :=
  Finset.sum_nonneg fun i hi =>
    div_nonneg (ha i hi) (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (hl i hi).le))

theorem gpos (ha : ∀ i ∈ s, 0 ≤ a i) (l : ι → ℝ) (j : ℕ) : 0 ≤ G s a l j :=
  Finset.sum_nonneg fun i hi =>
    mul_nonneg (ha i ((Finset.mem_filter.mp hi).1)) (Real.exp_nonneg _)

theorem hpos (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (k : ℕ) :
    0 ≤ H s a l k := by
  have := total_pos ha hl
  unfold H
  positivity

theorem tpos (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (b : Bool) (k j : ℕ) :
    0 ≤ terminal s a l b k j := by
  unfold terminal
  split
  · exact hpos ha hl k
  · exact le_rfl

theorem lpos (ha : ∀ i ∈ s, 0 ≤ a i) (l : ι → ℝ) (b : Bool) (k j : ℕ) :
    0 ≤ L * Variance.loss (slow s l) a l (wt b k) (u b k) j := by
  refine mul_nonneg (by unfold L; positivity) (div_nonneg (sq_nonneg _) ?_)
  exact mul_nonneg (wt_mem b k j).1 (Finset.sum_nonneg fun i hi =>
    mul_nonneg (ha i (Finset.mem_filter.mp hi).1) (Real.exp_nonneg _))

theorem paid (ha : ∀ i ∈ s, 0 ≤ a i) (_hl : ∀ i ∈ s, 0 < l i) (b : Bool) (k j : ℕ) :
    8 * G s a l j + 16 * terminal s a l b k j ≤ r s a l b k j :=
  le_add_of_nonneg_left (lpos ha l b k j)

theorem positive (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (b : Bool) (k j : ℕ) :
    0 ≤ r s a l b k j := by
  apply le_trans _ (paid ha hl b k j)
  have := tpos ha hl b k j
  have := gpos ha l j
  positivity

theorem edge (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (hk : m ≤ k)
    (h : ¬ reg b k (j+1)) :
    A (slow s l) a l b k j ≤ terminal s a l b k j := by
  unfold reg at h
  have hb : b = true := by cases b <;> simp_all
  subst b
  have hk' : 2 ≤ k := le_trans (show 2 ≤ m by unfold m; decide) hk
  have hj : 1 ≤ j := by omega
  have hs : slow s l ⊆ s := Finset.filter_subset _ _
  have hmass : Hat.profile (slow s l) a l j ≤ total s a l :=
    (Variance.terminal _ a l (fun i hi => ha i (hs hi))
      (fun i hi => hl i (hs hi)) hj).trans (subtotal ha hl hs)
  change wt true k j * Hat.profile (slow s l) a l j ≤ _
  apply (mul_le_mul_of_nonneg_left hmass (wt_mem true k j).1).trans
  change Variance.recent k j * _ ≤ _
  rw [Variance.recent_eq hk' j]
  by_cases he : j < 5*k
  · have hh : band true k j := ⟨rfl,by omega,he⟩
    have hd : (Variance.width k j : ℝ) ≤ (m:ℝ)+1 := by
      exact_mod_cast (show Variance.width k j ≤ m+1 by unfold Variance.width; omega)
    have hu : Taper.cut ((Variance.width k j:ℝ)/k) ≤ 105*((m:ℝ)+1)^4/(k:ℝ)^4 := by
      apply (Taper.cut_fourth (by positivity)).trans
      rw [div_pow,← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) hd 4) (by positivity)
          (by norm_num)) (by positivity)
    rw [terminal,if_pos hh,H,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hu (total_pos ha hl)
  · have hd : Variance.width k j = 0 := by unfold Variance.width; omega
    rw [hd,Nat.cast_zero,zero_div,Taper.before le_rfl,zero_mul]
    exact tpos ha hl true k j

theorem fast_total (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (hk : 2 ≤ k) :
    Summable (G s a l) ∧
      rest (G s a l) k ≤ (384/α^4) * total s a l / (k:ℝ)^4 := by
  have hs : fast s l ⊆ s := Finset.filter_subset _ _
  have hp : 0 < α := by unfold α; norm_num
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨_,hg,_,hz⟩ := Area.tail (fast s l) a l (fun i hi => ha i (hs hi))
    (fun i hi => hl i (hs hi)) (α:=α) (c:=(k:ℝ))
    (fun i hi => (Finset.mem_filter.mp hi).2.le) (by linarith)
  constructor
  · apply (summable_nat_add_iff k).mp
    simpa only [G,Nat.cast_add] using hg
  · unfold rest G
    simp only [Nat.cast_add]
    refine hz.trans ?_
    have hu : Real.exp (-(α*((k:ℝ)-1))) ≤ 384/α^4/(k:ℝ)^4 := by
      rw [div_right_comm,le_div_iff₀ (pow_pos hp _)]
      exact Variance.discount hp hk'
    rw [mul_div_right_comm]
    exact mul_le_mul hu (subtotal ha hl hs)
      (total_pos (fun i hi => ha i (hs hi)) (fun i hi => hl i (hs hi))) (by positivity)

theorem terminal_total (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (b : Bool) (k : ℕ) :
    Summable (terminal s a l b k) ∧
      rest (terminal s a l b k) k ≤ ((m:ℝ)+1) * H s a l k := by
  let I := Finset.Ico (5*k-(m+1)) (5*k)
  have h (i : ℕ) (hi : i ∉ I) : terminal s a l b k i = 0 := by
    have hn : ¬band b k i := by
      rintro ⟨_,hl',hu'⟩
      apply hi
      exact Finset.mem_Ico.mpr ⟨by omega,hu'⟩
    exact if_neg hn
  have hs : Summable (terminal s a l b k) := summable_of_ne_finset_zero h
  refine ⟨hs,?_⟩
  have hd := Grid.drop hs (tpos ha hl b k) (Nat.zero_le k)
  have hz : rest (terminal s a l b k) 0 = ∑ i ∈ I, terminal s a l b k i := by
    unfold rest
    simp only [Nat.add_zero]
    exact tsum_eq_sum h
  rw [hz] at hd
  apply hd.trans
  have hn : (I.card:ℝ) ≤ (m:ℝ)+1 := by
    exact_mod_cast (show I.card ≤ m+1 by unfold I; rw [Nat.card_Ico];omega)
  have ht : ∀ i ∈ I, terminal s a l b k i ≤ H s a l k := by
    intro i _
    unfold terminal
    split
    · exact le_rfl
    · exact hpos ha hl k
  have hh := Finset.sum_le_card_nsmul I _ _ ht
  rw [nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hn (hpos ha hl k))

theorem extra_total (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (hk : 2 ≤ k)
    (b : Bool) :
    Summable (extra s a l b k) ∧ rest (extra s a l b k) k ≤ M * total s a l / (k:ℝ)^4 := by
  obtain ⟨hg,hf⟩ := fast_total ha hl hk
  obtain ⟨ht,hc⟩ := terminal_total ha hl b k
  refine ⟨(hg.mul_left 8).add (ht.mul_left 16),?_⟩
  unfold rest extra
  rw [((shift hg k).mul_left 8).tsum_add ((shift ht k).mul_left 16),tsum_mul_left,tsum_mul_left]
  refine (add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 8))
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 16))).trans ?_
  unfold M H
  exact le_of_eq (by ring)

def major (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (hk : m ≤ k) (b : Bool) :
    Allowance.Majorant s a l k L M where
  r := r s a l b k
  pos := positive ha hl b k
  t := slow s l
  small := Finset.filter_subset _ _
  w := wt b k
  u := u b k
  hw := fun j _ => wt_mem b k j
  hu := fun j _ => reciprocal ((show 2 ≤ m by unfold m; decide).trans hk) b j
  e := extra s a l b k
  eSum := (extra_total ha hl ((show 2 ≤ m by unfold m; decide).trans hk) b).1
  eTotal := (extra_total ha hl ((show 2 ≤ m by unfold m; decide).trans hk) b).2
  dominate := fun _ _ => le_rfl

#print axioms wt_mem
#print axioms reciprocal
#print axioms subtotal
#print axioms total_pos
#print axioms gpos
#print axioms hpos
#print axioms tpos
#print axioms lpos
#print axioms paid
#print axioms positive
#print axioms edge
#print axioms fast_total
#print axioms terminal_total
#print axioms extra_total
end
end Periodic.Reserve
