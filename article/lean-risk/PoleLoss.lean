import PoleGram
namespace Periodic.PoleLoss
noncomputable section
set_option maxHeartbeats 2400000

def left (t e : ℝ) := 2*t-t^2+e^2
def right (t e : ℝ) := t^2+2*e-e^2

structure Arcs (t e : ℝ) : Prop where
  init : 0 ≤ t
  term : 0 ≤ e
  sum : t+e ≤ 1
  cap : e ≤ 0.312

variable {a b t e Z d : ℝ}

/-- a,b are the entering lengths. t,e are the next lengths. Z is
the preceding even-knot charge plus the present depression. -/
structure Block (a b t e Z d : ℝ) : Prop where
  prev : Arcs a b
  cur : Arcs t e
  nonneg : 0 ≤ d
  size : d ≤ 0.0017
  sub : d ≤ Z
  first : 1-left a b ≤ Z
  second : left t e ≤ 1-right a b + 2*d

theorem intervals (h : Arcs t e) :
    0 ≤ left t e ∧ left t e ≤ 1 ∧ 0 ≤ right t e ∧ right t e ≤ 1 := by
  obtain ⟨u,v,w,_⟩ := h
  unfold left right
  have h₁ : 0 ≤ t*(1-t) := mul_nonneg u (by linarith)
  have h₂ : 0 ≤ e*(1-e) := mul_nonneg v (by linarith)
  have h₃ := mul_nonneg (sub_nonneg.mpr w) (show 0 ≤ 1-t+e by linarith)
  have h₄ := mul_nonneg (sub_nonneg.mpr w) (show 0 ≤ 1-e+t by linarith)
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg e,sq_nonneg t]

theorem transfer (h : Arcs t e) :
    right t e ^ 2 ≤ 4 * left t e ∧ (1-right t e)^2 ≤ 4 * (1-left t e) ∧
    e^2 ≤ left t e := by
  obtain ⟨_,_,h₁,h₂⟩ := intervals h
  obtain ⟨u,v,w,_⟩ := h
  have q := sub_nonneg.mpr w
  unfold left right at *
  have h₃ : t^2 + 2*e - e^2 ≤ 2*(t+e) := by
    nlinarith [mul_nonneg u q,mul_nonneg u v,sq_nonneg e]
  have h₄ : 1-(t^2 + 2*e - e^2) ≤ 2*(1-t-e) := by
    nlinarith [mul_nonneg q (show 0 ≤ 1-t+e by linarith)]
  constructor
  · nlinarith only [pow_le_pow_left₀ h₁ h₃ 2,mul_nonneg u q]
  constructor
  · nlinarith only [pow_le_pow_left₀ (sub_nonneg.mpr h₂) h₄ 2,mul_nonneg v q]
  · nlinarith only [mul_nonneg u q,mul_nonneg u v,u]

theorem small (h : Block a b t e Z d) {v : ℝ} (hv : 0 ≤ v) (hu : v ≤ 1)
    (hz : v^4 = Z) : right t e + d ≤ 5*v ∧ e ≤ 2*v := by
  have hd : 0 ≤ v^2 := sq_nonneg _
  have hx : v^2 ≤ v := by nlinarith
  have hy : Z ≤ v^2 := by nlinarith only [pow_le_pow_left₀ hd hx 2,hz]
  have hp := (intervals h.prev).2.2.2
  have ht := (transfer h.prev).2.1
  have hr : 1-right a b ≤ 2*v^2 := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hp) (by positivity)).mp
    nlinarith only [ht,h.first,hz]
  have hs : left t e ≤ 4*v^2 := by linarith [h.second,h.sub]
  have hq := (intervals h.cur).2.2.1
  have hm : right t e ≤ 4*v := by
    apply (sq_le_sq₀ hq (by positivity)).mp
    nlinarith only [(transfer h.cur).1,hs]
  refine ⟨by linarith [h.sub],?_⟩
  apply (sq_le_sq₀ h.cur.term (by positivity)).mp
  nlinarith only [(transfer h.cur).2.2,hs]

theorem fourthRoot (h : 0 ≤ Z) : ∃ v : ℝ, 0 ≤ v ∧ v^4 = Z := by
  refine ⟨Real.sqrt (Real.sqrt Z),Real.sqrt_nonneg _,?_⟩
  rw [show 4 = (2:ℕ)*2 by rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt h]

theorem upper (h : Block a b t e Z d) : (right t e+d)^4 ≤ 625*Z := by
  obtain ⟨v,hv,hz⟩ := fourthRoot (h.nonneg.trans h.sub)
  have hn : 0 ≤ right t e + d := add_nonneg (intervals h.cur).2.2.1 h.nonneg
  have hle : right t e+d ≤ 5*v := by
    rcases le_or_gt v 1 with hl|hl
    · exact (small h hv hl hz).1
    linarith only [hl,(intervals h.cur).2.2.2,h.size]
  nlinarith only [pow_le_pow_left₀ hn hle 4,hz]

#print axioms intervals
#print axioms transfer
#print axioms small
#print axioms fourthRoot
#print axioms upper
end
end Periodic.PoleLoss
