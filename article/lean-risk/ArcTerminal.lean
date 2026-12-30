import SixArcs

namespace Periodic.ArcTerminal
noncomputable section
open SixArcs
set_option maxHeartbeats 2300000

variable {t e u f r g R G F c : ℝ}

/-- Scalar comparisons when e is at least the test bound G. The last
inequality uses normalized knot-density ratio R as lower bound. -/
structure Data (t e u f r g R : ℝ) : Prop where
  th : t ≤ 1
  eh : e ≤ 1
  ub : 0 ≤ u ∧ u ≤ 1
  fb : 0 ≤ f ∧ f ≤ 1
  rl : 0 ≤ r
  gb : 0 ≤ g ∧ g ≤ 0.312
  right : e*(1-t) ≤ u*(1-f)
  first : t^2+h e+h u+f^2 ≤ 1
  second : (1-r)^2 ≤ u^2+h f+0.0017+g^2
  next : R*r*(1-g) ≤ f*(1-u)

theorem small (v : Data t e u f r g R) (he : 0.27 ≤ e) : u ≤ 0.50 := by
  by_contra! hw
  have a := ordered he v.eh
  have b := ordered hw.le v.ub.2
  have d := v.first
  unfold h at *
  linarith only [d,a,b,sq_nonneg t,sq_nonneg f]

theorem terminal (v : Data t e u f r g R) (he : G ≤ e)
    (hG : 0.27 ≤ G) (hl : 0 ≤ F) (hh : F < 1)
    (hgf : G ≤ 1-F)
    (gap : 1-G/(1-F) < (1+G/(1-F))*(h G+F^2)) : f < F := by
  by_contra! hf
  have hp : 0 < 1-F := by linarith
  have l0 : 0 ≤ G/(1-F) := div_nonneg (by linarith) hp.le
  have l1 : G/(1-F) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hx : G/(1-F)*(1-t) ≤ u := by
    apply (mul_le_mul_iff_left₀ hp).mp
    have eq := congrArg (fun z => z*(1-t)) (div_mul_cancel₀ G hp.ne')
    linarith only [eq,v.right,mul_le_mul_of_nonneg_left hf v.ub.1,
      mul_le_mul_of_nonneg_right he (sub_nonneg.mpr v.th)]
  have ha := square l0 l1 v.ub.2 hx v.first
  have hb := add_le_add (ordered he v.eh) (pow_le_pow_left₀ hl hf 2)
  linarith only [ha,gap,mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 1+G/(1-F) by linarith only [l0])]

theorem impossible (v : Data t e u f r g R) (he : 0.27 ≤ e)
    (hf : f < F) (hF : F ≤ 1) (hr : 0 < R)
    (cl : 1/3 ≤ c) (ch : c ≤ 1) (fc : F ≤ R*0.688*c)
    (hc : h F+0.0017+0.312^2 < (1-c)^2) : False := by
  have x := small v he
  have a : r ≤ c*(1-u) := by
    apply (mul_le_mul_iff_right₀ (show 0 < R*0.688 from mul_pos hr (by norm_num))).mp
    have b := sub_nonneg.mpr v.ub.2
    linarith only [v.next,mul_le_mul_of_nonneg_left v.gb.2 (mul_nonneg hr.le v.rl),
      mul_le_mul_of_nonneg_right (hf.le.trans fc) b]
  have b : 0 ≤ 1-c*(1-u) := by
    linarith only [ch,mul_nonneg (show 0 ≤ c by linarith only [cl]) v.ub.1]
  have d : 0 ≤ 2*c-(1+c)*u := by
    linarith only [cl,mul_le_mul_of_nonneg_left x (show 0 ≤ 1+c by linarith only [cl])]
  have ha := mul_nonneg (mul_nonneg (sub_nonneg.mpr ch) v.ub.1) d
  have hb := pow_le_pow_left₀ b (sub_le_sub_left a 1) 2
  linarith only [ha,hb,hc,v.second,ordered hf.le hF,pow_le_pow_left₀ v.gb.1 v.gb.2 2]

theorem gentle (he : 0.27 ≤ e) (v : Data t e u f r g 0.82) : False := by
  have hf : f < 0.187 :=
    terminal v he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [h])
  exact impossible (c:=1/3) v he hf (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num [h])

theorem medium (he : 0.28 ≤ e) (v : Data t e u f r g 0.60) : False := by
  have hf : f < 0.151 :=
    terminal v he (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [h])
  exact impossible (c:=0.37) v (by linarith only [he]) hf (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [h])

#print axioms small
#print axioms terminal
#print axioms impossible
#print axioms gentle
#print axioms medium
end
end Periodic.ArcTerminal
