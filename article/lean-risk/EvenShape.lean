import EvenBound
namespace Periodic.EvenShape
noncomputable section
set_option maxHeartbeats 2000000

/-- The preceding arc and the two balances, assuming positive current height.
The d terms are respectively the preceding and following depths. -/
theorem arc {a b t e X s d f : ℝ}
    (hb : 0 ≤ b) (hb' : b ≤ 0.312)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hs : 0 < s) (hs' : s ≤ 0.082) (hX : X ≤ s^2)
    (p : a^2 = X+b^2-2*d)
    (q : (1-t)^2=(1-a)^2+2*b-b^2+e^2+d+f) :
    a < 1 ∧ a^2 ≤ b^2+s^2 ∧ t ≤ a-b ∧ t ≤ s := by
  have g : a^2 ≤ b^2+s^2 := by linarith
  have g' : a < 1 := by
    have r : b^2 ≤ (0.312:ℝ)^2 := by gcongr
    have w : s^2 ≤ (0.082:ℝ)^2 := by gcongr
    nlinarith only [g,r,w,sq_nonneg (a-1)]
  have c : a-b ≥ 0 := by
    by_contra! h
    have x : (1-t)^2 ≤ (1:ℝ)^2 := by gcongr <;> linarith
    nlinarith only [q,x,hd,hf,sq_nonneg e,mul_pos (sub_pos.mpr h)
      (show 0 < 2-a-b by linarith)]
  have v : t ≤ a-b := by
    by_contra! h
    have g₀ := mul_self_lt_mul_self (show 0 ≤ 1-t by linarith) (show 1-t < 1-a+b by linarith)
    nlinarith only [g₀,q,hd,hf,sq_nonneg e,mul_nonneg hb c]
  refine ⟨g',g,v,v.trans ?_⟩
  by_contra! h
  nlinarith only [mul_self_lt_mul_self hs.le h,g,mul_nonneg hb c]

theorem small {a b s L x P : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (g : a^2 ≤ b^2+s^2) (h : b < 0.51*s) (hp : 0 ≤ P)
    (hm : P ≤ 1.01*L^2) (hl : L^2*s ≤ 5)
    (hx : x ≤ 2.05*P*a*b/2) : x < 3*s := by
  have h₁ := mul_self_lt_mul_self hb h
  have h₂ : a ≤ 1.123*s := by
    by_contra! c
    nlinarith only [g,h₁,sq_nonneg s,mul_self_lt_mul_self (by positivity : 0 ≤ 1.123*s) c]
  have h₃ : a*b ≤ (1.123*s)*(0.51*s) :=
    (mul_le_mul_of_nonneg_right h₂ hb).trans (mul_le_mul_of_nonneg_left h.le (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left h₃ hp
  have h₅ := mul_le_mul_of_nonneg_right hm (sq_nonneg s)
  have h₆ := mul_le_mul_of_nonneg_right hl hs.le
  linarith only [hx,h₄,h₅,h₆,hs]

theorem origin {e q : ℝ} (h : e ≤ 0.312) (hq : 0 < q)
    (hroot : e*(1-e)^2 ≤ (1-e)*(2*q)) :
    2*e-e^2 ≤ 10*q := by
  have g : e*(1-e) ≤ 2*q := by
    apply (mul_le_mul_iff_left₀ (show 0 < 1-e by linarith)).mp
    linarith
  by_cases he : 0 ≤ e
  · nlinarith only [g,hq,mul_le_mul_of_nonneg_left h he]
  nlinarith only [hq,he,sq_nonneg e]

theorem barrier {g h q X t e d : ℝ}
    (hs : t+e ≤ 1) (he : 0 ≤ e)
    (hγ : g=t^2+2*e-e^2) (ha : g ≤ h) (hb : h < 0.000729)
    (hd : 0 ≤ d) (hr : 1.75*q < h)
    (bal : X+2*t-t^2+e^2=1+2*d) :
    q ≤ 1/2400 ∧ 0.946 < X := by
  have u : (t+e)^2 ≤ g := by
    nlinarith only [mul_le_mul_of_nonneg_right hs he,hγ]
  have v : t+e < 0.027 := by
    by_contra! a
    linarith only [mul_self_le_mul_self (show (0:ℝ) ≤ 0.027 by norm_num) a,u,ha,hb]
  constructor
  · linarith
  nlinarith only [v,bal,hd,mul_le_mul_of_nonneg_left (show e ≤ 2 by nlinarith [sq_nonneg t, hγ,he]) he,sq_nonneg t]

#print axioms arc
#print axioms small
#print axioms origin
#print axioms barrier
end
end Periodic.EvenShape
