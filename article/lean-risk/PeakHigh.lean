import PeakBase
namespace Periodic.PeakHigh
noncomputable section
open Real PeakBase
set_option maxHeartbeats 2500000

variable {m : ℕ} {u L e x y t X : ℝ}

theorem scaleBound (m : ℕ) : 17*gap m*b m ≤ 0.015 := by
  induction m with
  | zero => rw [first.1,first.2]; norm_num
  | succ m ih =>
    obtain ⟨p,q,_⟩ := small m
    have h := pow_le_pow_left₀ p.le q 3
    have z : b m^4 ≤ b m := by
      rw [show 4=3+1 by decide,pow_succ]
      linarith only [p,mul_le_mul_of_nonneg_right h p.le]
    rw [scale,step]
    have hp : 0 ≤ 4*gap m+6 := by linarith only [(small m).2.2]
    linarith only [mul_le_mul_of_nonneg_left z hp,ih,q]

theorem product (h : L ≤ 17*gap m) : L*b m ≤ 0.015 :=
  (mul_le_mul_of_nonneg_right h (small m).1.le).trans (scaleBound m)

theorem start (he : 0 ≤ e) (he' : e ≤ 0.312)
    (low : e*(1-e)^2 ≤ y) (hi : y ≤ cap m * (1.03*b m))
    (hx : X ≤ 2*e) : X ≤ fac m*b m := by
  obtain ⟨p,q,_⟩ := small m
  have h : e < 0.001 := by
    have g := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.688 by norm_num)
      (show 0.688 ≤ 1-e by linarith) 2
    have f : cap m ≤ 2 := by cases m <;> norm_num [cap]
    linarith only [q,low,hi,mul_le_mul_of_nonneg_left g he,
      mul_le_mul_of_nonneg_right f (show 0 ≤ 1.03*b m by positivity)]
  have g := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.999 by norm_num)
    (show 0.999 ≤ 1-e by linarith) 2
  have d := mul_le_mul_of_nonneg_left g he
  cases m <;> rw [fac] <;> rw [cap] at hi <;> linarith only [hx,d,p,hi,low]

theorem largeRoot (hp : 0 < u) (hq : u ≤ 1/16384) (hL : 0 < L)
    (h : L*u ≤ 0.015) (ht : t ≤ 100*u^2) (hx : (1-t)*x ≤ t*9*L) :
    x ≤ 0.002 := by
  have z := mul_le_mul_of_nonneg_right ht hL.le
  have p := mul_le_mul_of_nonneg_right h hp.le
  have q := pow_le_pow_left₀ hp.le hq 2
  by_contra! bad
  have g : 0.99 ≤ 1-t := by linarith only [ht,q]
  linarith only [hx,z,p,q,hq,mul_le_mul g bad.le (by norm_num) (by linarith only [g])]

theorem entering (hu : u ≤ 1/16384) (he : 0 ≤ e) (he' : e ≤ 10*u)
    (hx : x ≤ 0.002) (hy : 0 ≤ y) (h : e*((1-e)^2-x) ≤ y*(1-e)) :
    0.99*e ≤ y := by
  have g : 0.99 ≤ (1-e)^2-x := by nlinarith only [hu,he',hx,sq_nonneg e]
  linarith only [mul_le_mul_of_nonneg_left g he,h,mul_nonneg he hy]

theorem propagate (hi : y ≤ cap m*(1.03*b m)) (he : 0.99*e ≤ y)
    (ht : 0 ≤ t) (ht' : t ≤ 100*b m^2) (hx : X ≤ 2*e+t^2+2048*b m^4) :
    X ≤ fac m*b m := by
  obtain ⟨p,q,_⟩ := small m
  have g := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le q 3) p.le
  have w := pow_le_pow_left₀ ht ht' 2
  cases m <;> rw [fac] <;> rw [cap] at hi <;> linarith only [hi,he,w,hx,g,p]

#print axioms scaleBound
#print axioms product
#print axioms start
#print axioms largeRoot
#print axioms entering
#print axioms propagate
end
end Periodic.PeakHigh
