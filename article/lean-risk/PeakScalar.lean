import RateTransfer
namespace Periodic.PeakScalar
noncomputable section
open Real
set_option maxHeartbeats 2600000
variable {u v a Z X d r e t : ℝ}

theorem lower (hu : 0 < u) (hv : v ≤ 2.2/64*u^4) (hz : 3/64*u^4 ≤ v+d) :
    u^4/128 < d := by linarith only [hv,hz,show 0 < u^4 by positivity]

theorem fourth (hu : 0 < u) (hr : 0 ≤ r) (hm : r ≤ 1.03*u) (hd : d ≤ (6*r)^4)
    (hv : v ≤ 2.2/64*u^4) : d ≤ 2048*u^4 ∧ v+d ≤ 2049*u^4 := by
  have h := pow_le_pow_left₀ hr hm 4
  rw [mul_pow] at h hd
  constructor <;> linarith only [h,hd,hv,show 0 < u^4 by positivity]

theorem window (hu : 0 < u) (hs : u ≤ 1/16384)
    (_hz : 0 ≤ Z) (hh : Z ≤ 2049*u^4)
    (hx : X^4 ≤ 625*Z) (ha : a ≤ 2*√Z+2*Z)
    (ht : t ≤ a) (he : e^2 ≤ a) :
    X ≤ 0.0021 ∧ t ≤ 100*u^2 ∧ e ≤ 10*u := by
  have x : X ≤ 34*u := by
    by_contra! no
    have w := pow_lt_pow_left₀ no (by positivity) (by decide : (4:ℕ) ≠ 0)
    rw [mul_pow] at w
    linarith only [w,hx,hh,show 0 < u^4 by positivity]
  have s : √Z ≤ 46*u^2 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,← pow_mul, show 2*2=4 by decide]
    linarith only [hh,show 0 < u^4 by positivity]
  have q : u^4 ≤ u^2/16384 := by
    have k := pow_le_pow_left₀ hu.le hs 2
    linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg u),sq_nonneg u]
  have f : a ≤ 100*u^2 := by linarith only [ha,s,q,hh,sq_nonneg u]
  refine ⟨by linarith only [x,hs],ht.trans f,?_⟩
  by_contra! p
  nlinarith only [he,f,hu,p]

theorem deficit (hu : 0 < u) (hs : u ≤ 1/16384)
    (_hz : 0 ≤ Z) (hh : Z < 3/64*u^4)
    (ha : a ≤ 2*√Z+2*Z) (he : e^2 ≤ a) :
    e < 0.66*u ∧ √Z < u^2/4 := by
  have s : √Z ≤ 0.217*u^2 := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,← pow_mul, show 2*2=4 by decide]
    linarith only [hh,show 0 < u^4 by positivity]
  have q : u^4 ≤ u^2/16384 := by
    have k := pow_le_pow_left₀ hu.le hs 2
    linarith only [mul_le_mul_of_nonneg_left k (sq_nonneg u),sq_nonneg u]
  have g : 0 < u^2 := by positivity
  refine ⟨?_,by linarith only [s,g]⟩
  by_contra! p
  have z := pow_le_pow_left₀ (show 0 ≤ 0.66*u by positivity) p 2
  linarith only [z,he,ha,s,hh,q,g]

#print axioms lower
#print axioms fourth
#print axioms window
#print axioms deficit
end
end Periodic.PeakScalar
