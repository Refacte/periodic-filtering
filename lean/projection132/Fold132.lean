import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/- Algebra for stationary correction. Vanishing products refer to
   the jet quotient. Branch and Taylor expansion remain hypotheses. -/
namespace Filter132.Fold
section
variable {R : Type} [CommRing R]

theorem center_row (v w ft fw : R) (hv : IsUnit v)
    (hf : v*ft+w*fw = 0) (wt : R) (ht : v*wt = w) :
    ft+wt*fw = 0 := by
  apply hv.mul_right_inj.mp
  rw [mul_zero,mul_add,← mul_assoc v wt,ht,hf]

theorem fold_correction (v u R₀ d g b c e : R)
    (hTaylor : 0 = R₀ + d*v + g*u + b*v^2 + c*v*u + e*u^2)
    (hcenter : g*u = 0) (hu : u^2 = 0) (hv : v^2 = 0)
    (hvu : v*u = 0) (H : R) (hH : H*d = -1) :
    v = H*R₀ := by
  rw [hv,hu,mul_assoc c v u,hvu,hcenter] at hTaylor
  simp only [mul_zero,add_zero] at hTaylor
  calc
    v = -(H*d)*v := by rw [hH,neg_neg,one_mul]
    _ = H*R₀ := by rw [eq_neg_of_add_eq_zero_left hTaylor.symm]; ring

theorem truncated_inverse (R₀ H H₀ d t : R) (h : H*d = -1)
    (hd : H₀*d+1 = t) (hz : t*R₀ = 0) :
    H₀*R₀ = H*R₀ := by
  have he : H*R₀-H₀*R₀ = H*(t*R₀) := by
    rw [← hd]
    linear_combination -(H₀*R₀)*h
  rw [hz,mul_zero] at he
  exact (sub_eq_zero.mp he).symm

theorem newton (v N c : R) (h : v = N + c*v^2) (h0 : v^2 = 0) :
    v = N := by simpa [h0] using h

theorem doubled (Z v N c u : R) (K : ℕ)
    (h : v = N + c*v^2) (h0 : v = Z^K * u) : Z^(2*K) ∣ v-N := by
  refine ⟨c*u^2, ?_⟩
  have hu : v-N = c*v^2 := by linear_combination h
  rw [hu, h0, mul_pow, ← pow_mul, Nat.mul_comm K 2]
  ring
end

theorem strip_sign {x y z c q H : ℝ} (h : c*(x-q*y) = H*z)
    (hc : 0 < c) (hp : 0 < H) : (q*y ≤ x ↔ 0 ≤ z) := by
  constructor
  · intro hh
    have ht : 0 ≤ H*z := by rw [← h]; exact mul_nonneg hc.le (sub_nonneg.mpr hh)
    exact nonneg_of_mul_nonneg_right ht hp
  · intro hh
    have ht : 0 ≤ c*(x-q*y) := by rw [h]; exact mul_nonneg hp.le hh
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ht hc)

#print axioms center_row
#print axioms fold_correction
#print axioms truncated_inverse
#print axioms newton
#print axioms doubled
#print axioms strip_sign
end Filter132.Fold
