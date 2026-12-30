import Local
import SoftArc
import Mathlib.Analysis.Convex.Deriv

namespace Periodic.ClipChord
noncomputable section
open Set
set_option maxHeartbeats 1900000

variable {K D W : ℝ → ℝ} {P l r t g : ℝ}

def quad (P l r x : ℝ) : ℝ := P/2 * ((x-l)*(x-r))

/-- The endpoints can be clipped. Equality is required only in the interior. -/
structure Arc (K : ℝ → ℝ) (l r : ℝ) : Prop where
  left : 0 ≤ l
  right : r ≤ 1
  gap : l < r
  lo : K l ≤ 0
  hi : K r ≤ 0
  cutL : 0 < l → K l = 0
  cutR : r < 1 → K r = 0

theorem convex (c : Local.Cell K D W) (bound : ∀ x ∈ Ioo (0:ℝ) 1, P ≤ W x)
    (l r : ℝ) : ConvexOn ℝ (Icc 0 1) (fun x => K x - quad P l r x) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => D x - P/2*((x-l)+(x-r)))
    (f'' := fun x => W x - P) (convex_Icc _ _)
  · have q : Continuous (quad P l r) :=
      continuous_const.mul ((continuous_id'.sub continuous_const).mul
        (continuous_id'.sub continuous_const))
    exact (c.cont.sub q).continuousOn
  · rw [interior_Icc]
    intro x hx
    have a := hasDerivAt_id' x
    have b := (((a.sub_const l).mul (a.sub_const r)).const_mul (P/2))
    apply HasDerivAt.hasDerivWithinAt
    exact ((c.first x hx).sub b).congr_deriv (by ring)
  · rw [interior_Icc]
    intro x hx
    have a := hasDerivAt_id' x
    have b := (((a.sub_const l).add (a.sub_const r)).const_mul (P/2))
    apply HasDerivAt.hasDerivWithinAt
    exact ((c.second x hx).sub b).congr_deriv (by ring)
  · rw [interior_Icc]
    exact fun x hx => sub_nonneg.mpr (bound x hx)

theorem outside {f : ℝ → ℝ} (h : Arc f l r)
    (c : ConvexOn ℝ (Icc 0 1) f) (ht : t ∈ Icc (0:ℝ) 1) (ext : t < l ∨ r < t) :
    0 ≤ f t := by
  have h1 : l ∈ Icc (0:ℝ) 1 := ⟨h.left,h.gap.le.trans h.right⟩
  have h2 : r ∈ Icc (0:ℝ) 1 := ⟨h.left.trans h.gap.le,h.right⟩
  rcases ext with a|a
  · have s := c.slope_mono_adjacent ht h2 a h.gap
    rw [h.cutL (ht.1.trans_lt a)] at s
    have v := s.trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h.hi) (sub_nonneg.mpr h.gap.le))
    linarith only [(div_le_iff₀ (sub_pos.mpr a)).mp v]
  · have s := c.slope_mono_adjacent h1 ht h.gap a
    rw [h.cutR (a.trans_le ht.2)] at s
    have v := (div_nonneg (sub_nonneg.mpr h.lo) (sub_nonneg.mpr h.gap.le)).trans s
    linarith only [(le_div_iff₀ (sub_pos.mpr a)).mp v]

theorem inside {f : ℝ → ℝ} (h : Arc f l r)
    (c : ConvexOn ℝ (Icc 0 1) f) (ht : t ∈ Icc l r) :
    f t ≤ 0 := by
  have h1 : l ∈ Icc (0:ℝ) 1 := ⟨h.left,h.gap.le.trans h.right⟩
  have h2 : r ∈ Icc (0:ℝ) 1 := ⟨h.left.trans h.gap.le,h.right⟩
  have hs : t ∈ segment ℝ l r := by rw [segment_eq_Icc h.gap.le]; exact ht
  exact (c.le_on_segment h1 h2 hs).trans (max_le h.lo h.hi)

theorem comparison (c : Local.Cell K D W)
    (bound : ∀ x ∈ Ioo (0:ℝ) 1, P ≤ W x) (h : Arc K l r)
    (ht : t ∈ Icc (0:ℝ) 1) :
    P/2 * (|t-l| * |t-r|) ≤ |K t| := by
  have k : Arc (fun x => K x - quad P l r x) l r := by
    refine ⟨h.left,h.right,h.gap,?_,?_,?_,?_⟩
    · simpa [quad] using h.lo
    · simpa [quad] using h.hi
    · intro p; simp [quad,h.cutL p]
    · intro p; simp [quad,h.cutR p]
  have v := convex c bound l r
  rcases lt_or_ge t l with a|a
  · have u := outside k v ht (.inl a)
    rw [abs_of_neg (sub_neg.mpr a),abs_of_neg (sub_neg.mpr (a.trans h.gap))]
    apply le_trans _ (le_abs_self _)
    unfold quad at u
    linarith only [u]
  rcases lt_or_ge r t with b|b
  · have u := outside k v ht (.inr b)
    rw [abs_of_pos (sub_pos.mpr (h.gap.trans b)),abs_of_pos (sub_pos.mpr b)]
    exact (sub_nonneg.mp u).trans (le_abs_self _)
  have u := inside k v (show t ∈ Icc l r from ⟨a,b⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr a),abs_of_nonpos (sub_nonpos.mpr b)]
  apply le_trans _ (neg_le_abs _)
  unfold quad at u
  linarith only [u]

def near (l r t : ℝ) := min |t-l| |t-r|

theorem barrier (c : Local.Cell K D W) (hp : 0 ≤ P)
    (bound : ∀ x ∈ Ioo (0:ℝ) 1, P ≤ W x) (h : Arc K l r)
    (width : g ≤ r-l) (ht : t ∈ Icc (0:ℝ) 1) :
    P*g/4 * near l r t ≤ |K t| := by
  have span : g ≤ |t-l|+|t-r| := by
    linarith only [width, le_abs_self (t-l), neg_le_abs (t-r)]
  have a := SoftArc.distance (le_min (abs_nonneg (t-l)) (abs_nonneg (t-r)))
    (min_le_left _ _) (min_le_right _ _) span
  unfold near
  linarith only [mul_le_mul_of_nonneg_left a hp,comparison c bound h ht]

#print axioms convex
#print axioms outside
#print axioms inside
#print axioms comparison
#print axioms barrier
end
end Periodic.ClipChord
