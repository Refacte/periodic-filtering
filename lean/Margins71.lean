import Rolle71
import Mathlib.Tactic.NormNum
/-! Directed rational bounds by halving and repeated squaring.
All arithmetic is checked by Lean. -/
open Real
namespace FilterRolle
set_option maxHeartbeats 4000000
private theorem lowerStep {x l r : ℝ} (hl : l ≤ exp (-(x / 2)))
    (hn : 0 ≤ l) (hr : r ≤ l^2) : r ≤ exp (-x) := by
  rw [show -x = -(x/2) + -(x/2) by ring, exp_add]
  exact hr.trans (by rw [sq]; exact mul_self_le_mul_self hn hl)

private theorem upperStep {x u r : ℝ} (hu : exp (-(x / 2)) ≤ u)
    (hr : u^2 ≤ r) : exp (-x) ≤ r := by
  rw [show -x = -(x/2) + -(x/2) by ring, exp_add]
  exact le_trans (mul_self_le_mul_self (exp_pos _).le hu) (by rw [← sq]; exact hr)

private theorem lowerStart {x l : ℝ} (h : l ≤ 1-x) : l ≤ exp (-x) :=
  h.trans (by linarith [add_one_le_exp (-x)])
private theorem upperStart {x u : ℝ} (h : 1 ≤ (1+x)*u) (hu : 0 ≤ u) : exp (-x) ≤ u := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm u]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp x]) hu)

private theorem loA : 56135556987/100000000000 ≤ exp (-((7217:ℝ)/12500)) := by
  refine lowerStep (l := 74923665812/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 86558457595/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 93036797879/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 96455584535/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 98211804044/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99101868824/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99549921559/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99774706995/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99887289980/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99943629102/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99971810578/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99985904296/100000000000) ?_ (by norm_num) (by norm_num)
  exact lowerStart (by norm_num)

private theorem hiB : exp (-((13:ℝ)/12)) ≤ 33851391862/100000000000 := by
  refine upperStep (u := 58181948972/100000000000) ?_ (by norm_num)
  refine upperStep (u := 76277092873/100000000000) ?_ (by norm_num)
  refine upperStep (u := 87336757939/100000000000) ?_ (by norm_num)
  refine upperStep (u := 93454137382/100000000000) ?_ (by norm_num)
  refine upperStep (u := 96671680125/100000000000) ?_ (by norm_num)
  refine upperStep (u := 98321757574/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99157328309/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99577772775/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99788663071/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99894275647/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99947123844/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99973558426/100000000000) ?_ (by norm_num)
  exact upperStart (by norm_num) (by norm_num)

private theorem loC : 20522682337/100000000000 ≤ exp (-((19:ℝ)/12)) := by
  refine lowerStep (l := 45301967217/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 67306736080/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 82040682640/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 90576311826/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 95171588106/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 97555926579/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 98770403755/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99383300285/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99691173273/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99845467235/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99922703744/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99961344401/100000000000) ?_ (by norm_num) (by norm_num)
  exact lowerStart (by norm_num)

private theorem hiD : exp (-((28867:ℝ)/10000)) ≤ 5581664086/100000000000 := by
  refine upperStep (u := 23625545678/100000000000) ?_ (by norm_num)
  refine upperStep (u := 48606116567/100000000000) ?_ (by norm_num)
  refine upperStep (u := 69718087012/100000000000) ?_ (by norm_num)
  refine upperStep (u := 83497357450/100000000000) ?_ (by norm_num)
  refine upperStep (u := 91376888462/100000000000) ?_ (by norm_num)
  refine upperStep (u := 95591259256/100000000000) ?_ (by norm_num)
  refine upperStep (u := 97770782576/100000000000) ?_ (by norm_num)
  refine upperStep (u := 98879109308/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99437975295/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99718591694/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99859196719/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99929573560/100000000000) ?_ (by norm_num)
  exact upperStart (by norm_num) (by norm_num)

private theorem loE : 442603355/100000000000 ≤ exp (-((65:ℝ)/12)) := by
  refine lowerStep (l := 6652844171/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 25793107939/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 50786915578/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 71264939191/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 84418563830/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 91879575440/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 95853834269/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 97904971411/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 98946941040/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99472077007/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99735689203/100000000000) ?_ (by norm_num) (by norm_num)
  refine lowerStep (l := 99867757161/100000000000) ?_ (by norm_num) (by norm_num)
  exact lowerStart (by norm_num)

private theorem hiF : exp (-((95:ℝ)/12)) ≤ 36741231/100000000000 := by
  refine upperStep (u := 1916800212/100000000000) ?_ (by norm_num)
  refine upperStep (u := 13844855403/100000000000) ?_ (by norm_num)
  refine upperStep (u := 37208675605/100000000000) ?_ (by norm_num)
  refine upperStep (u := 60998914420/100000000000) ?_ (by norm_num)
  refine upperStep (u := 78101801784/100000000000) ?_ (by norm_num)
  refine upperStep (u := 88375223781/100000000000) ?_ (by norm_num)
  refine upperStep (u := 94008097407/100000000000) ?_ (by norm_num)
  refine upperStep (u := 96957772977/100000000000) ?_ (by norm_num)
  refine upperStep (u := 98467138161/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99230609270/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99614561822/100000000000) ?_ (by norm_num)
  refine upperStep (u := 99807094849/100000000000) ?_ (by norm_num)
  exact upperStart (by norm_num) (by norm_num)

private theorem sqrtbounds : 173205/100000 ≤ √3 ∧ √3 ≤ 173206/100000 := by
  constructor <;> nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg 3]

theorem marginOne : 13/100 < W 1 := by
  have hp : 0 < √3 := by positivity
  have hx : 2/√3 ≤ 115471/100000 := by
    rw [div_le_iff₀ hp]
    linarith [sqrtbounds.1]
  have ha : 56135556987/100000000000 ≤ exp (-√3*(1/3)) :=
    loA.trans (exp_le_exp.mpr (by linarith [sqrtbounds.2]))
  have hv := mul_le_mul hx (sub_le_sub_left ha 1)
    (show 0 ≤ 1-exp (-√3*(1/3)) by rw [sub_nonneg,exp_le_one_iff]; linarith) (by norm_num)
  unfold W
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 1/3)]
  have hb := hiB
  have hc := loC
  norm_num at hv hb hc ⊢
  linarith only [hv,hb,hc]

theorem marginFive : W 5 < -58/1000 := by
  have hp : 0 < √3 := by positivity
  have hx : 115469/100000 ≤ 2/√3 := by
    rw [le_div_iff₀ hp]
    linarith [sqrtbounds.2]
  have ha : exp (-√3*(5/3)) ≤ 2790832043/50000000000 :=
    le_trans (exp_le_exp.mpr (show -√3*(5/3) ≤ -((28867:ℝ)/10000) by linarith [sqrtbounds.1])) (by convert hiD using 1; norm_num)
  have hv := mul_le_mul hx (sub_le_sub_left ha 1) (by norm_num) (by positivity)
  unfold W
  rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 5/3)]
  have hb := loE
  have hc := hiF
  norm_num at hv hb hc ⊢
  linarith only [hv,hb,hc]

#print axioms marginOne
#print axioms marginFive
end FilterRolle
