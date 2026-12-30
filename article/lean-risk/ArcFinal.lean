import ArcProfile
import ArcObstruction

namespace Periodic.ArcFinal
noncomputable section
open Set ProfileLaw ProfileUnique Physical
set_option maxHeartbeats 3000000

variable {p K D L F : ℝ → ℝ} {x z X : ℕ → ℝ} {U a b d : ℝ}

/-- Simultaneous strict bounds for every normalized depression. In the
second bound no positive lower bound for the depression is used. -/
theorem bounds (sol : Solution U X)
    (hn : p 0=1) (hp : ∀ u ∈ Ici (0:ℝ), 0 < p u)
    (hm : AntitoneOn p (Ici 0)) (hc : Continuous p) (c : ConvexOn ℝ (Ici (-2:ℝ)) p)
    (g : ArcPhysical.Chain p x z) (hx : 0 < x 0)
    (neg : ∀ j, ∃ u ∈ Ioo (0:ℝ) 1, ArcSecant.K p x j u < 0)
    (left : Local.Cell K D (fun u => p (u-2))) (right : Local.Cell L F (fun u => p (u-1)))
    (join : K 1 = L 0) (jump : D 1 ≤ F 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ka : K a=0) (lb : L (1-b)=0) (matchEnd : L 1=x 0/2)
    (hd : 0 ≤ d) (al : d < (1-a)^2) (eq : a^2+b^2=1+2*d)
    (bal : Frame.left (cells p 0) (x 0/2) (x 1/2) + (-1/2+2*b-b^2) = -d) :
    d < U^2 ∧ 1-a < 0.027 ∧ (1-a)^2 < 0.000729 := by
  have v := ArcProfile.profile sol
  have no := ArcObstruction.compare (d:=d) v hn hp hm hc c g hx neg left right join jump ha hb ka lb matchEnd
  have d₀ : d < U^2 := by
    by_contra! k
    obtain ⟨prod,top,uu,vv,ww⟩ := ArcReference.bounds v ha hb k al eq
    exact no prod top uu vv ww bal
  have a₀ : 1-a < 0.027 := by
    by_contra! m
    obtain ⟨pu,tl,tu⟩ := ArcProfile.estimates sol
    have hl : 0.2308 < b := by
      by_contra! k
      linarith only [hd,eq,pow_le_pow_left₀ hb.1.le k 2,
        pow_le_pow_left₀ ha.1.le (show a ≤ 0.973 by linarith only [m]) 2]
    refine no (ProfileMatch.product sol) tl ?_ (by linarith only [m,hl]) ?_ bal
    · linarith only [pu,hl,mul_le_mul_of_nonneg_right m hb.1.le]
    · linarith only [tu,hd,pow_le_pow_left₀ (sub_nonneg.mpr hb.2.le) (sub_le_sub_left hl.le 1) 2]
  exact ⟨d₀,a₀,by linarith only [pow_lt_pow_left₀ a₀ (sub_nonneg.mpr ha.2.le) (by decide : (2:ℕ) ≠ 0)]⟩

#print axioms bounds
end
end Periodic.ArcFinal
