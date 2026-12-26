import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter92.Normalize92
set_option maxHeartbeats 1000000

/- Common-budget normalization.  P is already divided by p_N, while
   Q and C are the coefficients in the p_B units, with p_N = t p_B.
   The formulas below do not require the multiplier m to be positive. -/

theorem priceCoefficients {t m Q C L M β : ℝ} (ht : t ≠ 0) (hm : m ≠ 0)
    (hL : L = Q / (t*m^2))
    (hM : M = (C + 2*β*Q*(1-m)) / (t*m^3)) :
    Q = (t*L)*m^2 ∧ C = (t*M)*m^3 + 2*(t*L)*m*(β*m*(m-1)) := by
  rw [hL, hM]
  constructor
  · field_simp
  · field_simp
    ring

theorem exactResidual {d ε u g m a β P t Q C L M b : ℝ}
    (hu : u = β*m*(m-1)+a*d) (hg : g = m+u*d) (he : ε = g*d)
    (hq : Q = (t*L)*m^2)
    (hc : C = (t*M)*m^3 + 2*(t*L)*m*(β*m*(m-1)))
    (hp : t*P = Q*d^2 + C*d^3 + b*d^4) :
    t*(P-L*ε^2-M*ε^3) =
      d^4*(b-t*L*(2*m*a+u^2)-t*M*u*(g^2+g*m+m^2)) := by
  rw [he, mul_sub, mul_sub, hp, hq, hc]
  have hu' : β*m*(m-1) = u-a*d := by linarith
  rw [hu', hg]
  ring

theorem smallCorrection {m d u c : ℝ} (hm : 2*c ≤ |m|) (hu : |u*d| ≤ c) :
    c ≤ |m + u*d| := by
  have h := abs_sub (m + u*d) (u*d)
  rw [add_sub_cancel_right] at h
  linarith

theorem absorbScale {d ε g c : ℝ} (hc : 0 ≤ c) (he : ε = g*d) (hg : c ≤ |g|) :
    c^4*d^4 ≤ ε^4 := by
  rw [he, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := pow_le_pow_left₀ hc hg 4
  rw [← abs_pow, abs_of_nonneg (show 0 ≤ g^4 by positivity)] at h
  exact h

theorem residualBound {a b m g u X Y A B U V W : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hu : |u| ≤ U)
    (hx : |X| ≤ V) (hy : |Y| ≤ W) (hm : |m| ≤ 1) (hg : |g| ≤ 1) :
    |b-X*(2*m*a+u^2)-Y*u*(g^2+g*m+m^2)| ≤
      B+V*(2*A+U^2)+W*U*3 := by
  have hu0 := (abs_nonneg u).trans hu
  have hv0 := (abs_nonneg X).trans hx
  have hw0 := (abs_nonneg Y).trans hy
  have hq : |2*m*a+u^2| ≤ 2*A+U^2 := by
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
      apply mul_le_mul _ ha (abs_nonneg _) (by norm_num)
      simpa using mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ 2 by norm_num)
    · rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hu _
  have ht : |g^2+g*m+m^2| ≤ 3 := by
    apply (abs_add_le _ _).trans
    have h := abs_add_le (g^2) (g*m)
    rw [abs_pow, abs_mul] at h
    rw [abs_pow]
    nlinarith [pow_le_pow_left₀ (abs_nonneg g) hg 2,
      pow_le_pow_left₀ (abs_nonneg m) hm 2, mul_le_mul hg hm (abs_nonneg m) zero_le_one]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add hb (mul_le_mul hx hq (abs_nonneg _) hv0)
  · rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hy hu (abs_nonneg _) hw0) ht
      (abs_nonneg _) (mul_nonneg hw0 hu0)

theorem fourthOrder {d ε u g m a β P t Q C L M b A B U V W c t₀ : ℝ}
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (h0 : 0 < c)
    (hmin : 2*c ≤ |m|) (hsmall : |u*d| ≤ c)
    (hu : u = β*m*(m-1)+a*d) (hg : g = m+u*d) (he : ε = g*d)
    (hL : L = Q / (t*m^2))
    (hM : M = (C + 2*β*Q*(1-m)) / (t*m^3))
    (hp : t*P = Q*d^2 + C*d^3 + b*d^4)
    (ha : |a| ≤ A) (hb : |b| ≤ B) (hu' : |u| ≤ U)
    (hx : |t*L| ≤ V) (hy : |t*M| ≤ W) (hm : |m| ≤ 1) (hg' : |g| ≤ 1) :
    t₀*c^4*|P-L*ε^2-M*ε^3| ≤ ε^4*(B+V*(2*A+U^2)+W*U*3) := by
  have ht' := ht₀.trans_le ht
  have hm' : m ≠ 0 := abs_pos.mp (by linarith only [h0, hmin])
  obtain ⟨hq, hC⟩ := priceCoefficients ht'.ne' hm' hL hM
  have h := congrArg abs (exactResidual hu hg he hq hC hp)
  simp only [abs_mul t, abs_of_pos ht', abs_mul (d^4),
    abs_of_nonneg (show 0 ≤ d^4 by positivity)] at h
  have hs := absorbScale h0.le he (show c ≤ |g| from hg.symm ▸ smallCorrection hmin hsmall)
  have hbound := residualBound ha hb hu' hx hy hm hg'
  apply le_trans _ (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ ε^4))
  calc
    _ ≤ t*c^4*|P-L*ε^2-M*ε^3| := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (by positivity)) (abs_nonneg _)
    _ = c^4*(t*|P-L*ε^2-M*ε^3|) := by ring
    _ = c^4*d^4*|b-t*L*(2*m*a+u^2)-t*M*u*(g^2+g*m+m^2)| := by
      rw [h, ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (abs_nonneg _)

/- Local displacement.  e is signed ε₀.  Q,C' are the differences of
   normalized coefficients at the displaced rate, a = ε/ε₀, and b
   is the normalized quartic residual difference. -/

theorem displacedGap {e ε a P Q C' b : ℝ} (he : e ≠ 0)
    (hε : ε = a*e) (hp : P = Q*ε^2 + C'*ε^3 + b*ε^4) :
    P/e^3 = Q/e*a^2 + C'*a^3 + b*e*a^4 := by
  rw [hp, hε]
  field_simp

theorem ratioPowers {a : ℝ} (ha : |a| ≤ 2) :
    |a^2-1| ≤ |a-1| * 3 ∧ |a^3-1| ≤ |a-1| * 7 := by
  have h : |a+1| ≤ 3 := (abs_add_le a 1).trans (by rw [abs_one]; linarith)
  have h' : |a^2+a+1| ≤ 7 := by
    apply (abs_add_le (a^2+a) 1).trans
    rw [abs_one]
    have h'' := abs_add_le (a^2) a
    rw [abs_pow] at h''
    linarith [pow_le_pow_left₀ (abs_nonneg a) ha 2]
  constructor
  · rw [show a^2-1 = (a-1)*(a+1) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · rw [show a^3-1 = (a-1)*(a^2+a+1) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left h' (abs_nonneg _)

theorem shiftedError {a e G q c b J S T C : ℝ}
    (ha : |a| ≤ 2) (ht : J*T = -C) (hg : G = q*a^2+c*a^3+b*e*a^4) :
    |G-J*(S-T)| ≤ |q-J*S| * 4 + |c-C| * 8 + |b*e| * 16 +
      |J*S| * (|a-1| * 3) + |C| * (|a-1| * 7) := by
  obtain ⟨h₂,h₃⟩ := ratioPowers ha
  have hI : G-J*(S-T) =
      (q-J*S)*a^2 + (c-C)*a^3 + (b*e)*a^4 +
      (J*S)*(a^2-1) + C*(a^3-1) := by
    rw [hg]
    linear_combination ht
  rw [hI]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [pow_le_pow_left₀ (abs_nonneg a) ha 2]) (abs_nonneg _)
        · rw [abs_mul, abs_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [pow_le_pow_left₀ (abs_nonneg a) ha 3]) (abs_nonneg _)
      · rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (by nlinarith [pow_le_pow_left₀ (abs_nonneg a) ha 4]) (abs_nonneg _)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)

#print axioms priceCoefficients
#print axioms exactResidual
#print axioms smallCorrection
#print axioms absorbScale
#print axioms residualBound
#print axioms fourthOrder
#print axioms displacedGap
#print axioms ratioPowers
#print axioms shiftedError

end Filter92.Normalize92
end
