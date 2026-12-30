import Spatial
import SpikeForce

namespace Periodic.SpatialForce
noncomputable section
open Grid Frame Tail
set_option maxHeartbeats 2200000
variable {N s : ℕ} {P : Physical.Cells} {D : Path} {x z : Path}

theorem tailBound (g : Weighted.Pair P N D x z) (hd : ∀ j, D j ≤ 0.0000003) (h : Contacts.Lawful P N x)
    (hp : ∀ i < N, Continuous (P i)) (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    {s : ℕ} (hs : s < N) {c : ℝ} (hc : 0 < c)
    (hu : ∀ i, s ≤ i → i < N → ∀ t ∈ Set.Ioo (0:ℝ) 1, P i t ≤ c)
    (j : ℕ) (hj : s ≤ j) (hj' : j ≤ N) : |x j| ≤ max |x s| (c/4) := by
  by_contra! he
  have hjm := Finset.mem_Icc.mpr ⟨hj,hj'⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (Finset.Icc s N) (fun i => |x i|) ⟨j,hjm⟩
  obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp hm
  have hv := he.trans_le (hmax j hjm)
  have hxlt := lt_of_le_of_lt (le_max_left _ _) hv
  have hw := lt_of_le_of_lt (le_max_right _ _) hv
  have hl : s < m := hm₁.lt_of_ne (by rintro rfl; exact lt_irrefl _ hxlt)
  have hr : m < N := hm₂.lt_of_ne (by
    rintro rfl
    rw [g.ends.2 m le_rfl,abs_zero] at hw
    linarith)
  have h₁ := abs_le.mp (hmax (m-1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have h₂ := abs_le.mp (hmax (m+1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hb := g.balance m (by omega) hr
  unfold Frame.A Frame.B at hb
  rw [show m-1+1 = m by omega] at hb
  have hN : 1 ≤ N := by omega
  have hm₀ : m-1 < N := by omega
  rcases lt_or_ge (x m) 0 with hx|hx
  · rw [abs_of_neg hx] at h₁ h₂
    have a := left_neg (hp m hr) (hq m hr) hx h₂.2
    have b := right_neg (hp (m-1) hm₀) (hq (m-1) hm₀) hx h₁.2
    linarith only [a,b,hb,(g.box _ hm₀.le).1,hd (m-1),hd (m+1),
      (g.box (m+1) (by omega)).1,(g.box m hm₂).2]
  · rw [abs_of_nonneg hx] at h₁ h₂ hw
    have a := left_pos (hp m hr) hc (hu m hl.le hr) hw h₂.1
    have b := right_pos (hp (m-1) hm₀) hc (hu (m-1) (by omega) hm₀) hw h₁.1
    linarith only [a,b,hb,Spatial.top g h hN hm₂ hx,
      (g.box _ hm₀.le).2,(g.box (m+1) (by omega)).2]

theorem localBound (g : Weighted.Pair P N D x z) (hd : ∀ j, D j ≤ 0.0000003) (h : Contacts.Lawful P N x)
    (hp : ∀ i < N, Continuous (P i)) (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    {s : ℕ} (hs : s < N) {c : ℝ} (hc : 0 < c)
    (hu : ∀ i, s ≤ i → i < N → ∀ t ∈ Set.Ioo (0:ℝ) 1, P i t ≤ c)
    (h0 : 0 < s) (hb : 0 < Frame.B P x (s-1)) : x s ≤ c/4 := by
  by_contra! hx
  have hy : 0 ≤ x s := by linarith
  have h₁ := tailBound g hd h hp hq hs hc hu (s+1) (by omega) (by omega)
  rw [abs_of_nonneg hy,max_eq_left hx.le] at h₁
  have ha : 0 < Frame.A P x s := left_pos (hp s hs) hc (hu s le_rfl hs) hx (abs_le.mp h₁).1
  linarith only [ha,hb,g.balance s h0 hs, Spatial.top g h (by omega) hs.le hy,
    (g.box (s-1) (by omega)).2,(g.box (s+1) (by omega)).2]

open Physical Set SpikeForce
variable {q : ℝ}
theorem firstBound (hn : 4 ≤ N) (hq : 0 < q)
    (hc : ∀ i < N, Continuous (P i)) (hp : ∀ i < N, ∀ t ∈ Ioo (0:ℝ) 1, 0 < P i t)
    (hu : ∀ i, 1 ≤ i → i < N → ∀ t ∈ Ioo (0:ℝ) 1, P i t ≤ q)
    (g : Weighted.Pair P N D x z) (hd : ∀ j, D j ≤ 0.0000003) (hb : -(q/4) ≤ Frame.tap P N x 2) :
    x 1 ≤ 2*q := by
  by_contra! h
  have law := Dual.lawful hc hp x
  have h1 : 1 < N := by omega
  have h2 : 2 < N := by omega
  have ha : x 2 ≤ q/4 := by
    by_contra! e
    have hr : 0 < B P x (2-1) :=
      Tail.right_pos (hc 1 h1) hq (hu 1 le_rfl h1) e (show -x 2 ≤ x 1 by linarith)
    exact e.not_ge (localBound g hd law hc hp h2 hq
      (fun j hj => hu j (by omega)) (by omega) hr)
  have hh := (abs_le.mp (tailBound g hd law hc hp h2 hq
    (fun j hj => hu j (by omega)) 3 (by omega) (by omega))).1
  have h3 : 2*x 2 - x 3 ≤ 3*q/4 := by
    rw [neg_le] at hh
    rcases le_max_iff.mp hh with hh|hh
    · rw [le_abs] at hh
      rcases hh with hh|hh <;> linarith
    · linarith
  simp only [Frame.tap,if_pos h2,if_pos (show (0:ℕ) < 2 by omega)] at hb
  have hl := (hats (hc 2 h2) (hu 2 (by omega) h2)).1
  have hr := (hats (hc 1 h1) (hu 1 le_rfl h1)).2
  change -(q/4) ≤ L (P 2) + x 2 - x 3 + (R (P 1) + x 2 - x 1) at hb
  linarith

theorem lastBound (hn : 4 ≤ N) (hq : 0 < q)
    (hc : ∀ i < N, Continuous (P i)) (hp : ∀ i < N, ∀ t ∈ Ioo (0:ℝ) 1, 0 < P i t)
    (hu : ∀ i, 1 ≤ i → i < N → ∀ t ∈ Ioo (0:ℝ) 1, P i t ≤ q)
    (g : Weighted.Pair P N D x z) (hd : ∀ j, D j ≤ 0.0000003) (h : x 3 ≤ 0.026*q) (ha : 0.399 ≤ A P x 3) :
    x 4 ≤ q/4 := by
  have h3 : 3 < N := by omega
  have b := (abs_le.mp (tailBound g hd (Dual.lawful hc hp x) hc hp h3 hq
    (fun j hj => hu j (by omega)) 4 (by omega) hn)).2
  by_contra! h4
  have hv : x 4 ≤ |x 3| := (le_max_iff.mp b).resolve_right h4.not_ge
  rw [le_abs] at hv
  rcases hv with hv|hv
  · linarith
  · have f : A P x 3 ≤ -1/4 := Tail.left_neg (hc 3 h3) (hp 3 h3)
      (show x 3 < 0 by linarith) hv
    linarith

theorem force (hn : 4 ≤ N) (hq : 0 < q)
    (hc : ∀ i < N, Continuous (P i)) (hp : ∀ i < N, ∀ t ∈ Ioo (0:ℝ) 1, 0 < P i t)
    (hu : ∀ i, 1 ≤ i → i < N → ∀ t ∈ Ioo (0:ℝ) 1, P i t ≤ q)
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, 0.96*q ≤ P 3 t)
    (hw : ∀ u ≤ 2*q, kernel (P 0) 0 u (1-1/10000000) < 0)
    (g : Weighted.Pair P N D x z) (hd : ∀ j, D j ≤ 0.0000003) : Frame.tap P N x 2 < -(q/4) := by
  by_contra! ht
  have h := firstBound hn hq hc hp hu g hd ht
  have h0 : B P x 0 ≤ -0.4999998 := by
    unfold B
    rw [g.ends.1]
    exact FourCells.first (hc 0 (by omega)) (hp 0 (by omega)) (hw _ h)
  have H1 : z 0 + z 2 - 2*z 1 = B P x 0 + A P x 1 := g.balance 1 (by omega) (by omega)
  have H2 : z 1 + z 3 - 2*z 2 = B P x 1 + A P x 2 := g.balance 2 (by omega) (by omega)
  have H3 : z 2 + z 4 - 2*z 3 = B P x 2 + A P x 3 := g.balance 3 (by omega) (by omega)
  have h1 : 0.4999992 ≤ A P x 1 := by
    linarith only [h0,H1,hd 0,hd 2,hd 4,(g.box 0 (by omega)).1,(g.box 2 (by omega)).1,(g.box 1 (by omega)).2]
  have h2 : -0.003*q ≤ x 2 ∧ 0.498 ≤ B P x 1 :=
    FourCells.second (hc 1 (by omega)) (hp 1 (by omega)) hq h h1
  have h3 : A P x 2 ≤ -0.4979 := by
    linarith only [h2.2,H2,hd 0,hd 2,hd 4,(g.box 1 (by omega)).2,(g.box 3 (by omega)).2,(g.box 2 (by omega)).1]
  have h4 : x 3 ≤ 0.026*q ∧ B P x 2 ≤ -0.40 :=
    FourCells.third (hc 2 (by omega)) (hu 2 (by omega) (by omega)) hq h2.1 h3
  have h5 : 0.399 ≤ A P x 3 := by
    linarith only [h4.2,H3,hd 0,hd 2,hd 4,(g.box 2 (by omega)).1,(g.box 4 hn).1,(g.box 3 (by omega)).2]
  have h6 := lastBound hn hq hc hp hu g hd h4.1 h5
  have h7 : A P x 3 ≤ 0.326 := FourCells.fourth (hc 3 (by omega)) hl hq h4.1 h6
  linarith only [h5,h7]


#print axioms tailBound
#print axioms localBound
#print axioms firstBound
#print axioms lastBound
#print axioms force
end
end Periodic.SpatialForce

