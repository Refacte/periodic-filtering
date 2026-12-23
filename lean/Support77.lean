import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter77.Support
set_option maxHeartbeats 500000

theorem offOrigin {z s t : ℝ} (hw : |s| ≤ 1/2)
    (he : z = -s*t+t^2/2) : -(1/8) ≤ z := by
  obtain ⟨lo,hi⟩ := abs_le.mp hw
  nlinarith [sq_nonneg (t-s)]

theorem lowImpossible {D b u v : ℝ} (hD : 1/4 < D) (hb : -(1/8) ≤ b)
    (he : v^2=u^2+2*(b+D)) (hv : |v| ≤ 1/2) : False := by
  obtain ⟨l,r⟩ := abs_le.mp hv
  nlinarith

theorem interior {u x w : ℝ} (hx : 2 < x) (hy : x ≤ 4)
    (hw : -1 ≤ w) (hg : x*w+x^2/2-(x-min x u)^2 ≤ 0) : u ≤ 2 := by
  by_contra! hu
  have hm : 2 < min x u := lt_min hx hu
  have hp := mul_pos (sub_pos.mpr hm) (show 0 < x-2+(x-min x u) by
    linarith [min_le_left x u])
  nlinarith [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ w+1 by linarith),
    mul_nonneg (show 0 ≤ x-2 by linarith) (show 0 ≤ 4-x by linarith)]

theorem twoOnly {a b c D v : ℝ} (ha : 0 < a) (hb : a < b) (hc : b < c)
    (h1 : a/2+D/a=v) (h2 : b/2+D/b=v) (h3 : c/2+D/c=v) : False := by
  have pb : 0 < b := by linarith
  have pc : 0 < c := by linarith
  field_simp at h1 h2 h3
  have h : a+b=2*v := by
    have p : (a-b)*(a+b-2*v)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr hb.ne))
  have h' : b+c=2*v := by
    have p : (b-c)*(b+c-2*v)=0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr hc.ne))
  linarith

theorem decayGap {H a W : ℝ} (hh : 100 < H)
    (ha : 7/10 < a) (hw : 0 ≤ W)
    (hs : W ≤ a * Real.exp (-(97/(4*H)))) : W < a-1/H := by
  rw [Real.exp_neg, ← div_eq_mul_inv] at hs
  have hx : 0 < H := by linarith
  have he := Real.add_one_le_exp (97/(4*H))
  have e := (le_div_iff₀ (Real.exp_pos _)).mp hs
  by_contra! hf
  have g := le_trans (mul_le_mul_of_nonneg_left he hw) e
  field_simp at g hf
  nlinarith

theorem massComparison {a x y z : ℝ}
    (hx : a ≤ x) (hy : x ≤ y) (hz : z ≤ a/8) :
    z ≤ y/8 := by linarith

#print axioms offOrigin
#print axioms lowImpossible
#print axioms interior
#print axioms twoOnly
#print axioms decayGap
#print axioms massComparison
end Filter77.Support
end
