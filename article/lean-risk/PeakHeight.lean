import PeakBridge
import PoleDecay
namespace Periodic.PeakHeight
noncomputable section
open PeakBase PeakBridge PolePower
set_option maxHeartbeats 2700000
variable {N m : ℕ} {p : PeakBridge.Grid N} {x y z t e r : ℝ}

/-- At distance 2m+2 from the final lag, y denotes x_{j+1}/m_j.
The first inequality comes from the right hat. -/
def Ceiling (p : PeakBridge.Grid N) (m : ℕ) (y : ℝ) :=
  (m = 0 → y ≤ 2*ratio p (2*m+2)) ∧
  (0 < m → ∀ l : ℕ, 62 ≤ l → F (2*m+1)-F (2*m) = (l:ℤ) →
    y ≤ ratio p (2*m+2) + 9*(l:ℝ)^2/2 * ratio p (2*m+1)*ratio p (2*m+2))

theorem top (hd : 2*m+2 ≤ 4*N+1) (h : Ceiling p m y) :
    y ≤ cap m * (1.03*b m) := by
  obtain ⟨hl,hu⟩ := primary p hd
  have hp : 0 < ratio p (2*m+2) := lt_of_lt_of_le (by
    exact mul_pos (by norm_num) (PeakBase.small m).1) hl
  by_cases hm : m = 0
  · have he := h.1 hm
    subst m
    rw [cap]
    linarith only [he,hu]
  have hm' := Nat.pos_of_ne_zero hm
  obtain ⟨l,lg,ls,lt⟩ := secondary p hm' hd
  have eh := h.2 hm' l lg ls
  have gr : 9*(l:ℝ)^2/2 * ratio p (2*m+1) ≤ 0.001 := by
    have e := mul_le_mul_of_nonneg_left lt (sq_nonneg (l:ℝ))
    rw [← mul_div_assoc, mul_comm _ (1.03:ℝ),mul_div_assoc] at e
    linarith only [e,PoleDecay.small l lg]
  rw [show cap m = 1.001 by cases m with | zero => contradiction | succ => rfl]
  linarith only [eh,hu,mul_le_mul_of_nonneg_right gr hp.le]

theorem relative (hd : 2*m+2 ≤ 4*N+1) (hm : 0 < m) :
    ratio p (2*m+1) ≤ 1/64 := by
  obtain ⟨l,lg,_,lt⟩ := secondary p hm hd
  have g : (2:ℝ)^7 ≤ (2:ℝ)^l :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  exact lt.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [g]))

/-- Normalized curvature lower estimate in the final block,
and the two endpoint inequality for a positive midpoint otherwise. -/
def Bottom (p : PeakBridge.Grid N) (m : ℕ) (t e y : ℝ) :=
  (m = 0 → 0 < t → 1.98*t*(1-e)/2 ≤ y*mu p (2*m+2)) ∧
  (0 < m → 1/2 < t → 0.98*ratio p (2*m+2) ≤
    y+2*(ratio p (2*m+1)*ratio p (2*m+2)))

theorem bottom (hd : 2*m+2 ≤ 4*N+1) (h : Bottom p m t e y)
    (ht : 0.827 < t) (he : e < 0.16) : 0.67*b m ≤ y := by
  by_cases hm : m=0
  · have hw := h.1 hm (by linarith)
    subst m
    have g := PeakLow.flat ht.le he.le (endpoint p hd) hw
    exact (mul_le_mul_iff_left₀ (pos p hd)).mp (by linarith only [g])
  have g := Nat.pos_of_ne_zero hm
  have hs := h.2 g (by linarith)
  have hl := (primary p hd).1
  have hr : 0 ≤ ratio p (2*m+2) := (mul_nonneg (by norm_num) (small m).1.le).trans hl
  exact PeakLow.midpoint hl hr hs le_rfl
    (by linarith only [mul_le_mul_of_nonneg_right (relative (p:=p) hd g) hr])

#print axioms top
#print axioms relative
#print axioms bottom
end
end Periodic.PeakHeight
