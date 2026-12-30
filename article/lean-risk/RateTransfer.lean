import Mathlib.Analysis.SpecialFunctions.Log.Base
import PoleScale
namespace Periodic.RateTransfer
noncomputable section
open Real
set_option maxHeartbeats 2000000

def dy (x : ℝ) : ℝ := (2:ℝ)^x

theorem pos (x : ℝ) : 0 < dy x := by unfold dy; positivity

theorem mono : Monotone dy := fun _ _ h => rpow_le_rpow_of_exponent_le (by norm_num) h

theorem strict : StrictMono dy := fun _ _ h => rpow_lt_rpow_of_exponent_lt (by norm_num) h

theorem add (x y : ℝ) : dy (x+y) = dy x*dy y := rpow_add (by norm_num) _ _

theorem nat (n : ℕ) : dy n = 2^n := Real.rpow_natCast _ _

theorem pow (n : ℕ) (x : ℝ) : (dy x)^n = dy (↑n*x) := by
  unfold dy
  rw [mul_comm,Real.rpow_mul (by norm_num),Real.rpow_natCast]

theorem times (x : ℝ) : dy (x+1) = dy x*2 := by
  rw [add,show dy 1 = 2 by unfold dy;rw [rpow_one]]

variable {x y d b u v : ℝ}

/-- One fourth-root step absorbs the factor 1250. -/
theorem transfer (hx : x ≤ dy (-4*u+8*b+48))
    (hd : d ≤ dy (-4*u+8*b+48)) (hy : y^4 ≤ 625*(x+d)) :
    y ≤ dy (-u+2*b+15) := by
  by_contra! h
  have k := pow_lt_pow_left₀ h (pos _).le (by decide : (4:ℕ) ≠ 0)
  rw [pow] at k
  have he : dy (↑(4:ℕ)*(-u+2*b+15)) = dy (-4*u+8*b+48)*4096 := by
    rw [show ↑(4:ℕ)*(-u+2*b+15) = -4*u+8*b+48+↑(12:ℕ) by push_cast;ring,add,nat]
    norm_num
  rw [he] at k
  linarith only [k,hx,hd,hy,pos (-4*u+8*b+48)]

theorem recover (hx : x ≤ dy (-v+2*b+15))
    (hz : dy (-4*u-8*b-48) ≤ x+d)
    (h : 10*b+64 < v-4*u) : dy (-4*u-8*b-49) ≤ d := by
  have g := hx.trans (mono (show -v+2*b+15 ≤ -4*u-8*b-49 by linarith))
  rw [show -4*u-8*b-48 = -4*u-8*b-49+1 by ring,times] at hz
  linarith only [g,hz]

#print axioms pos
#print axioms mono
#print axioms strict
#print axioms add
#print axioms nat
#print axioms pow
#print axioms times
#print axioms transfer
#print axioms recover
end
end Periodic.RateTransfer
