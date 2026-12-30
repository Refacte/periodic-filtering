import PoleLoss
namespace Periodic.PoleTurn
noncomputable section
open PoleLoss
set_option maxHeartbeats 2000000
variable {a b t e v u y X : ℝ}

theorem narrow (h : Arcs t e) (hb : 1-left t e ≤ X+0.0017)
    (small : X ≤ 0.0021) (wide : 0.16 ≤ e) : 1-right t e < 0.025 := by
  have h₁ : (1-t)^2 ≤ e^2 + 0.004 := by
    unfold left at hb
    linarith only [small,hb]
  have h₂ : 1-t-e < 0.0125 := by
    by_contra! hn
    have hm : 0.0125+e ≤ 1-t := by linarith
    linarith only [pow_le_pow_left₀ (show 0 ≤ 0.0125+e by linarith) hm 2,wide,h₁]
  have h₃ : 1-t-e ≥ 0 := by linarith only [h.sum]
  unfold right
  linarith only [mul_le_mul_of_nonneg_left
    (show 1+t-e ≤ 2 by linarith only [wide,h.sum]) h₃,h₂]

theorem turn (h : Arcs t e) (k : Arcs a b) (hu : 0 ≤ u) (hv : u ≤ 0.312)
    (hb : 1-left t e ≤ X+0.0017) (small : X ≤ 0.0021)
    (bal : 0 < e → left a b ≤ 1-right t e)
    (neg : 0 < e → y < 0 → 1 ≤ a^2 + u^2)
    (curv : 0 < t → 0 < e → 0 ≤ y → e*(1-t) ≤ a*(1-b)) :
    0.827 < t ∧ e < 0.16 := by
  have step (r : ℝ) (he : e ≤ r) (p : ℝ) (hp : p ≤ 1)
      (hs : r^2+0.004 < (1-p)^2) : p < t := by
    by_contra! hn
    unfold left at hb
    linarith only [small,hb,hs,pow_le_pow_left₀ h.term he 2,
       pow_le_pow_left₀ (sub_nonneg.mpr hp) (sub_le_sub_left hn 1) 2]
  have tl := step 0.312 h.cap 0 (by norm_num) (by norm_num)
  have el : e < 0.16 := by
    by_contra! bad
    have ep : 0 < e := by linarith
    have ah : a < 0.025 := by
      have le : a ≤ left a b := by
        unfold left
        linarith only [mul_nonneg k.init (show 0 ≤ 1-a by linarith only [k.term,k.sum]),sq_nonneg b]
      exact (le.trans (bal ep)).trans_lt (narrow h hb small bad)
    have hy : 0 ≤ y := by
      by_contra! hn
      linarith only [neg ep hn,pow_le_pow_left₀ k.init ah.le 2,pow_le_pow_left₀ hu hv 2]
    linarith only [curv tl ep hy,pow_le_pow_left₀ (by norm_num) bad 2,ah,
       mul_nonneg k.init k.term,mul_le_mul_of_nonneg_left
         (show e ≤ 1-t by linarith only [h.sum]) ep.le]
  exact ⟨step 0.16 el.le 0.827 (by norm_num) (by norm_num),el⟩

#print axioms narrow
#print axioms turn
end
end Periodic.PoleTurn
