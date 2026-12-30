import ArcRows

namespace Periodic.ArcCut
noncomputable section
open ArcRows
set_option maxHeartbeats 3600000

/-- The two first cells to the right of the central pair. -/
structure Data (x e y f ℓ : ℝ) : Prop where
  xl : 0 ≤ x
  xh : x ≤ 1
  el : 0 ≤ e
  yh : y ≤ 1
  ll : 0 ≤ ℓ
  top : 0.40808 + e^2 ≤ (1-x)^2
  sec : 0.23621*(3+1.256*ℓ) < x*(1-e)*(3-ℓ*(1+x-e))
  next : y*(1-f)*(3-5*ℓ) ≤ e*(1-x)*(3-ℓ*(2+x-e))
  rule : ∀ C L : ℝ, 0.27 ≤ C → ℓ ≤ L →
    (0.312 ≤ C ∨ (0.28 ≤ C ∧ 1-4*L ≥ 0.60*(1-2*L)) ∨ 1-4*L ≥ 0.82*(1-2*L)) →
    f ≤ C ∧ (1-y)^2 ≤ x^2+2*e-e^2+C^2

variable {x e y f ℓ l v m T L C n : ℝ}

/-- Constrain the first initial arc and the initial drop. -/
theorem clip (h : Data x e y f ℓ) (g : Good l v m T L C n) (lo : l ≤ e) (hi : e ≤ v) :
    m ≤ x ∧ x ≤ T ∧ ℓ ≤ L := by
  obtain ⟨l₀,v₁,m₀,_,_,_,_,_,_,_,mhi,Tlo,Lhi,_⟩ := g
  have hT : x ≤ T := by
    by_contra! w
    have j := pow_lt_pow_left₀ (sub_lt_sub_left w 1) (sub_nonneg.mpr h.xh) (by decide : (2:ℕ) ≠ 0)
    linarith only [j,Tlo,h.top,pow_le_pow_left₀ l₀ lo 2]
  have hp : 0 ≤ x*(1-e) := mul_nonneg h.xl (by linarith only [v₁,hi])
  have hv : 0.23621 < x*(1-e) := by
    linarith only [h.sec,h.ll,mul_nonneg hp (mul_nonneg h.ll
      (show 0 ≤ 1+x-e by linarith only [v₁,hi,h.xl]))]
  have hm : m ≤ x := by
    apply (mul_le_mul_iff_left₀ (show 0 < 1-l by linarith only [lo,hi,v₁])).mp
    linarith only [hv,mhi,mul_le_mul_of_nonneg_left lo h.xl]
  refine ⟨hm,hT,?_⟩
  by_contra! hL
  have hF : 0 ≤ 3-ℓ*(1+x-e) := by
    by_contra! hn
    linarith only [h.sec,h.ll,mul_nonpos_of_nonneg_of_nonpos hp hn.le]
  have hw := mul_le_mul hT (sub_le_sub_left lo 1)
    (show 0 ≤ 1-e by linarith only [hi,v₁]) (h.xl.trans hT)
  have hz : L*(1+m-v) ≤ ℓ*(1+x-e) := mul_le_mul hL.le
    (by linarith only [hm,hi]) (by linarith only [m₀,v₁]) h.ll
  have hk := mul_le_mul hw (sub_le_sub_left hz 3) hF (hp.trans hw)
  linarith only [hk,hL,h.sec,Lhi]

theorem cut (h : Data x e y f ℓ) (g : Good l v m T L C n) (lo : l ≤ e) (hi : e ≤ v) :
    False := by
  obtain ⟨hm,hT,hL⟩ := clip h g lo hi
  obtain ⟨_,v₁,_,_,_,n₀,n₁,C₀,C₁,L₁,_,_,_,hr,hs,hf,hg⟩ := g
  obtain ⟨he,hb⟩ := h.rule C L C₀ hL hr
  have hy : n ≤ y := by
    by_contra! hn
    have j := pow_lt_pow_left₀ (sub_lt_sub_left hn 1) (sub_nonneg.mpr n₁) (by decide : (2:ℕ) ≠ 0)
    have k := pow_le_pow_left₀ (show 0 ≤ 1-v by linarith only [v₁]) (sub_le_sub_left hi 1) 2
    linarith only [j,k,hb,hs,pow_le_pow_left₀ h.xl hT 2]
  have hc : 0 ≤ 1-C := by linarith only [C₁]
  have j := mul_le_mul_of_nonneg_right
    (mul_le_mul hy (sub_le_sub_left he 1) hc (n₀.trans hy))
    (show 0 ≤ 3-5*ℓ by linarith only [hL,L₁])
  have hd : 0 ≤ 3-ℓ*(2+x-e) := by
    linarith only [hL,L₁,mul_le_mul_of_nonneg_left
      (show 2+x-e ≤ 3 by linarith only [h.xh,h.el]) h.ll]
  have hk := mul_le_mul hi (sub_le_sub_left hm 1) (sub_nonneg.mpr h.xh) (h.el.trans hi)
  have hv := mul_le_mul hk (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (show 2+m-v ≤ 2+x-e by linarith only [hm,hi]) h.ll) 3) hd
    ((mul_nonneg h.el (sub_nonneg.mpr h.xh)).trans hk)
  linarith only [j,hv,h.next,hg,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr hL)]

theorem entry (h : Data x e y f ℓ) : 0.234 < e := by
  have a0 := h.el
  have a1 : 0.07292 ≤ e := le_of_not_gt (fun u => cut h row0 a0 u.le)
  have a2 : 0.12491 ≤ e := le_of_not_gt (fun u => cut h row1 a1 u.le)
  have a3 : 0.15874 ≤ e := le_of_not_gt (fun u => cut h row2 a2 u.le)
  have a4 : 0.179 ≤ e := le_of_not_gt (fun u => cut h row3 a3 u.le)
  have a5 : 0.1905 ≤ e := le_of_not_gt (fun u => cut h row4 a4 u.le)
  have a6 : 0.19684 ≤ e := le_of_not_gt (fun u => cut h row5 a5 u.le)
  have a7 : 0.20027 ≤ e := le_of_not_gt (fun u => cut h row6 a6 u.le)
  have a8 : 0.20211 ≤ e := le_of_not_gt (fun u => cut h row7 a7 u.le)
  have a9 : 0.21358 ≤ e := le_of_not_gt (fun u => cut h row8 a8 u.le)
  have a10 : 0.21989 ≤ e := le_of_not_gt (fun u => cut h row9 a9 u.le)
  have a11 : 0.2233 ≤ e := le_of_not_gt (fun u => cut h row10 a10 u.le)
  have a12 : 0.22513 ≤ e := le_of_not_gt (fun u => cut h row11 a11 u.le)
  have a13 : 0.22943 ≤ e := le_of_not_gt (fun u => cut h row12 a12 u.le)
  have a14 : 0.23175 ≤ e := le_of_not_gt (fun u => cut h row13 a13 u.le)
  have a15 : 0.23299 ≤ e := le_of_not_gt (fun u => cut h row14 a14 u.le)
  have a16 : 0.23365 ≤ e := le_of_not_gt (fun u => cut h row15 a15 u.le)
  exact lt_of_not_ge (cut h row16 a16)

#print axioms clip
#print axioms cut
#print axioms entry
end
end Periodic.ArcCut
