import ArcNext

namespace Periodic.ArcStart
noncomputable section
open ArcContact
set_option maxHeartbeats 2200000

variable {q x z t e : ℕ → ℝ} {ℓ T E r u v b d : ℝ}

/-- Given the balance at the knot after the depression, the next
height must be strictly positive. -/
theorem nextPos (w : Contact q x z t e) (hb : 0.40808 ≤ b)
    (eq : (1-t 0)^2=b+(e 0)^2) : 0 < x 1 := by
  by_contra! m
  have ht : t 0 < 0.37 := by
    by_contra! h
    have k : 1-t 0 ≤ 1-0.37 := by linarith only [h]
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr (w.left 0).2) k 2,sq_nonneg (e 0),hb,eq]
  linarith only [lower w (j:=0) m,pow_le_pow_left₀ (w.left 0).1 ht.le 2,
    pow_le_pow_left₀ (w.right 1).1 (universal w 1).le 2]

theorem strict (hu : T*(1-E) < u) (hv : 1.256 ≤ v) (hl : 0 ≤ ℓ)
    (hs : u*(3+ℓ*v) ≤ r*(1-d)*(3-ℓ*(1+r-d))) (hp : 0.23621 ≤ T*(1-E)) :
    T*(1-E)*(3+1.256*ℓ) < r*(1-d)*(3-ℓ*(1+r-d)) := by
  linarith only [hs,mul_lt_mul_of_pos_right hu (show 0 < 3+1.256*ℓ by linarith only [hl]),
    mul_le_mul_of_nonneg_left hv (mul_nonneg hl (show 0 ≤ u by linarith only [hu,hp]))]

theorem enter (hr : 0 ≤ r) (hrt : r ≤ 1) (hd : 0.234 ≤ d)
    (hl : 0 ≤ ℓ) (hT : 0.314 ≤ T ∧ T ≤ 0.315) (hE : 0.248 ≤ E ∧ E ≤ 0.249)
    (hp : 0.23621 ≤ T*(1-E))
    (he : 0.40808 ≤ (1-T)^2-E^2)
    (hs : T*(1-E)*(3+1.256*ℓ) < r*(1-d)*(3-ℓ*(1+r-d)))
    (hb : (1-T)^2-E^2 < (1-r)^2-d^2) :
    ArcEntry.Entry ℓ r d T E ∧ ℓ ≤ 0.05 := by
  have hu : 0 < T*(1-E) := by linarith only [hp]
  have rh : r ≤ 0.321 := by
    by_contra! k
    linarith only [hb,he,pow_le_pow_left₀ (sub_nonneg.mpr hrt)
      (show 1-r ≤ 1-0.321 by linarith only [k]) 2,
      pow_le_pow_left₀ (by norm_num) hd 2]
  have dh : d ≤ 1 := by
    by_contra! k
    linarith only [hb,he,pow_le_pow_left₀ (sub_nonneg.mpr hrt) (sub_le_self 1 hr) 2,
      pow_le_pow_left₀ zero_le_one k.le 2]
  have hp' : T*(1-E) < r*(1-d) := by
    linarith only [hs,mul_nonneg hu.le hl,mul_nonneg (mul_nonneg hr (sub_nonneg.mpr dh))
      (mul_nonneg hl (show 0 ≤ 1+r-d by linarith only [dh,hr]))]
  have rl : 0.308 ≤ r := by
    linarith only [hp',hp,mul_le_mul_of_nonneg_left hd hr]
  have de : d ≤ 0.27 := by
    by_contra! k
    linarith only [hp',hp,mul_le_mul rh (sub_le_sub_left k.le 1) (sub_nonneg.mpr dh) (by norm_num)]
  have a : ArcEntry.Entry ℓ r d T E :=
    ⟨by linarith only [rl],by linarith only [rh],hd,de,hT.1,hT.2,hE.1,hE.2,hl,hp,hs,hb⟩
  exact ⟨a,by linarith only [(ArcEntry.gap a).1,hE.2,hd]⟩

#print axioms nextPos
#print axioms strict
#print axioms enter
end
end Periodic.ArcStart
