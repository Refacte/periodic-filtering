import PoleLoss
namespace Periodic.PoleBarrier
noncomputable section
open PoleLoss
set_option maxHeartbeats 2400000
variable {a b t e Z d r s p q x y z m : ℝ}

/-- p bounds the density on the last sixteenth of the entering
cell and thereafter. q is a positive lower bound on the cell after
the current one. x,y,z are three consecutive kernel heights. -/
structure Data (a b t e Z d r s p q x y z m : ℝ) : Prop extends Block a b t e Z d where
  next : Arcs r s
  third : 1 - left r s ≤ right t e + d + 0.0017
  lower : 0 < q
  order : q ≤ p
  tap : x ≤ m + p/2 + 2*y - z
  crossing : y < 0 → b = 0 ∧ (1-a ≤ 1/16 → m-p ≤ x)
  root : 0 < z → (1-e)*z ≤ e*(p/2 + max 0 (-y))
  curvature : 0 < r → q*r*(1-s) ≤ 2*z

theorem terminal (h : Data a b t e Z d r s p q x y z m)
    (hu : right t e+d ≤ 5/256) : q/8 ≤ z := by
  have hs := h.next.cap
  have ht : 1/2 ≤ r := by
    have w := h.third
    unfold left at w
    by_contra! hv
    nlinarith only [w,hu,sq_nonneg (1/2-r),hv,
      pow_le_pow_left₀ h.next.term hs 2]
  have h₁ := h.curvature (by linarith)
  have h₂ := mul_le_mul ht (show 1/2 ≤ 1-s by linarith) (by norm_num) h.next.init
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ h.lower.le]

theorem central (h : Data a b t e Z d r s p q x y z m)
    (hu : Z ≤ (1/16:ℝ)^2) (hz : 0 < z) : max 0 (-y) ≤ p := by
  have hp := h.lower.trans_le h.order
  rcases le_or_gt 0 y with hy|hy
  · exact max_le hp.le (by linarith)
  obtain ⟨hb,hx⟩ := h.crossing hy
  have hk : 1-a ≤ 1/16 := by
    have hw := h.first
    unfold left at hw
    rw [hb] at hw
    by_contra! hn
    nlinarith only [hw,hu,sq_nonneg (1-a-1/16),hn]
  exact max_le hp.le (by linarith only [hz,hp,h.tap,hx hk])

theorem lower (h : Data a b t e Z d r s p q x y z m) : (q/(256*p))^4 ≤ Z := by
  have hp := h.lower.trans_le h.order
  obtain ⟨v,hv,he⟩ := fourthRoot (h.nonneg.trans h.sub)
  have hv' : q/(256*p) ≤ v := by
    apply (div_le_iff₀ (by positivity)).mpr
    rcases le_or_gt v (1/256) with hle|hle
    · obtain ⟨ha,hb⟩ := small h.toBlock hv (by linarith) he
      have hterm := terminal h (by linarith)
      have hz : 0 < z := by linarith only [hterm,h.lower]
      have hm := central h (by
        nlinarith only [pow_le_pow_left₀ hv hle 4,he]) hz
      have h₃ : z/2 ≤ (1-e)*z := by
        nlinarith only [mul_le_mul_of_nonneg_right h.cur.cap hz.le,hz]
      have h₄ := mul_le_mul hb (add_le_add_right hm (p/2))
        (add_nonneg (by positivity) (le_max_left _ _)) (by positivity)
      nlinarith only [hterm,h₃,h.root hz,h₄,mul_nonneg hv hp.le]
    · nlinarith only [h.order,mul_le_mul_of_nonneg_right hle.le hp.le]
  rw [← he]
  exact pow_le_pow_left₀ (div_nonneg h.lower.le (by positivity)) hv' 4

theorem shift (h : Data a b t e Z d r s p q x y z m) :
    (right t e+d)^4 ≤ 625*Z ∧ (q/(256*p))^4 ≤ Z :=
  ⟨upper h.toBlock,lower h⟩

#print axioms terminal
#print axioms central
#print axioms lower
#print axioms shift
end
end Periodic.PoleBarrier
