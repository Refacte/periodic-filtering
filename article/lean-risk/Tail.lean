import TailPrice
import Isolate
import Mathlib.Data.Finset.Max

namespace Periodic.Tail
noncomputable section
open Grid Frame Contacts
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {c u v : ℝ}

theorem left_pos (hp : Continuous p) (hc : 0 < c)
    (hu : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ≤ c) (hx : c/4 < u) (hy : -u ≤ v) :
    0 < Frame.left p u v := by
  apply positive (ShapeCore.cell hp u v).cont hc hx
  intro t ht
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hy ht.1])
    (below hp hu u v t ht)

theorem right_pos (hp : Continuous p) (hc : 0 < c)
    (hu : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ≤ c) (hy : c/4 < v) (hx : -v ≤ u) :
    0 < Frame.right p u v := by
  unfold Frame.right Physical.R
  rw [← reflect]
  apply positive ((ShapeCore.cell hp u v).cont.comp (continuous_const.sub continuous_id')) hc hy
  intro t ht
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hx ht.1])
    (below hp hu u v (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)

theorem left_neg (hp : Continuous p) (hq : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < p t)
    (hx : u < 0) (hy : v ≤ -u) : Frame.left p u v ≤ -1/4 := by
  apply negative (ShapeCore.cell hp u v).cont (neg_pos.mpr hx)
  intro t ht
  exact (above hp hq u v t ht).trans (by linarith only [mul_le_mul_of_nonneg_left hy ht.1])

theorem right_neg (hp : Continuous p) (hq : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < p t)
    (hy : v < 0) (hx : u ≤ -v) : Frame.right p u v ≤ -1/4 := by
  unfold Frame.right Physical.R
  rw [← reflect]
  apply negative ((ShapeCore.cell hp u v).cont.comp (continuous_const.sub continuous_id')) (neg_pos.mpr hy)
  intro t ht
  exact (above hp hq u v (1-t) ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩).trans
    (by linarith only [mul_le_mul_of_nonneg_left hx ht.1])

variable {N s : ℕ} {P : Physical.Cells} {D : ℝ} {x z : Path}


theorem maximum (g : Frame.Stationary P N D x z) (h : Contacts.Lawful P N x)
    (hp : ∀ i < N, Continuous (P i)) (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    {s : ℕ} (hs : s < N) {c : ℝ} (hc : 0 < c)
    (hu : ∀ i, s ≤ i → i < N → ∀ t ∈ Set.Ioo (0:ℝ) 1, P i t ≤ c)
    (j : ℕ) (hj : s ≤ j) (hj' : j ≤ N) : |x j| ≤ max |x s| (c/4) := by
  by_contra! he
  have hjm := Finset.mem_Icc.mpr ⟨hj,hj'⟩
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (Finset.Icc s N) (fun i => |x i|) ⟨j,hjm⟩
  obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp hm
  have hv := he.trans_le (hmax j hjm)
  have hd := lt_of_le_of_lt (le_max_left _ _) hv
  have hw := lt_of_le_of_lt (le_max_right _ _) hv
  have hl : s < m := hm₁.lt_of_ne (by rintro rfl; exact lt_irrefl _ hd)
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
    linarith only [a,b,hb,Isolate.strict g h hN hm₀.le,
      Isolate.strict g h hN (show m+1 ≤ N by omega),(g.box m hm₂).2]
  · rw [abs_of_nonneg hx] at h₁ h₂ hw
    have a := left_pos (hp m hr) hc (hu m hl.le hr) hw h₂.1
    have b := right_pos (hp (m-1) hm₀) hc (hu (m-1) (by omega) hm₀) hw h₁.1
    linarith only [a,b,hb,Contacts.top g h hN hm₂ hx,
      (g.box _ hm₀.le).2,(g.box (m+1) (by omega)).2]

theorem limit (g : Frame.Stationary P N D x z) (h : Contacts.Lawful P N x)
    (hp : ∀ i < N, Continuous (P i)) (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t)
    {s : ℕ} (hs : s < N) {c : ℝ} (hc : 0 < c)
    (hu : ∀ i, s ≤ i → i < N → ∀ t ∈ Set.Ioo (0:ℝ) 1, P i t ≤ c)
    (h0 : 0 < s) (hb : 0 < Frame.B P x (s-1)) : x s ≤ c/4 := by
  by_contra! hx
  have hy : 0 ≤ x s := by linarith
  have h₁ := maximum g h hp hq hs hc hu (s+1) (by omega) (by omega)
  rw [abs_of_nonneg hy,max_eq_left hx.le] at h₁
  have ha : 0 < Frame.A P x s := left_pos (hp s hs) hc (hu s le_rfl hs) hx (abs_le.mp h₁).1
  linarith only [ha,hb,g.balance s h0 hs, Contacts.top g h (by omega) hs.le hy,
    (g.box (s-1) (by omega)).2,(g.box (s+1) (by omega)).2]

#print axioms left_pos
#print axioms right_pos
#print axioms left_neg
#print axioms right_neg
#print axioms maximum
#print axioms limit
end
end Periodic.Tail
