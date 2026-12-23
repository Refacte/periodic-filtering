import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Filter90.Secant90

/- Index zero denotes a fixed site on the comparison tail.
   D denotes the positive barrier P-C and r the elimination multiplier.
   No sign assumption on the initial forcing is needed. -/
theorem gain {u x y r F M : ℝ}
    (hu : u ≤ 0) (hx : 0 < x) (hy : 0 < y) (hM : y ≤ M)
    (hr : r*x ≤ y) (hf : 0 ≤ F) :
    u/x + F/M ≤ (F+r*u)/y := by
  rw [add_div, add_comm (F/y)]
  refine add_le_add ?_ (div_le_div_of_nonneg_left hf hy hM)
  rw [div_le_div_iff₀ hx hy]
  linarith only [mul_le_mul_of_nonpos_right hr hu]

theorem finiteGain (U D r F : ℕ → ℝ) {M : ℝ}
    (hd : ∀ j, 0 < D j) (hm : ∀ j, D j ≤ M)
    (hf : ∀ j, 0 ≤ F j) (hr : ∀ j, r j * D j ≤ D (j+1))
    (step : ∀ j, U (j+1) = F j + r j * U j)
    (hneg : ∀ j, U j ≤ 0) (n : ℕ) :
    U 0 / D 0 + (∑ i ∈ Finset.range n, F i) / M ≤ U n / D n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_div, ← add_assoc, step]
    exact le_trans (add_le_add_left ih _)
      (gain (hneg n) (hd n) (hd _) (hm _) (hr n) (hf n))

theorem reachesPositive (U D r F : ℕ → ℝ) {M : ℝ}
    (hd : ∀ j, 0 < D j) (hm : ∀ j, D j ≤ M)
    (hf : ∀ j, 0 ≤ F j) (hr : ∀ j, r j * D j ≤ D (j+1))
    (step : ∀ j, U (j+1) = F j + r j * U j)
    (diverges : ∀ K : ℝ, ∃ n : ℕ, K < ∑ i ∈ Finset.range n, F i) :
    ∃ J : ℕ, 0 < U J := by
  by_contra! hneg
  obtain ⟨n, hn⟩ := diverges (-(U 0 / D 0)*M)
  have hM := (hd 0).trans_le (hm 0)
  have h := finiteGain U D r F hd hm hf hr step hneg n
  have hu := div_nonpos_of_nonpos_of_nonneg (hneg n) (hd n).le
  linarith only [h, hu, (lt_div_iff₀ hM).mpr hn]

theorem persists (U r F : ℕ → ℝ) (initial : 0 < U 0)
    (hf : ∀ j, 0 < F j) (hr : ∀ j, 0 ≤ r j)
    (step : ∀ j, U (j+1) = F j + r j * U j) (j : ℕ) :
    0 < U j := by
  induction j with
  | zero => exact initial
  | succ j ih =>
    rw [step]
    exact add_pos_of_pos_of_nonneg (hf j) (mul_nonneg (hr j) ih.le)

/- The terminal estimate is for a single pair of rates.
   Its lower bound can depend on the parameter difference. -/
theorem backLower (x r : ℕ → ℝ) {θ B : ℝ}
    (ht : 0 ≤ θ) (hb : 0 < B)
    (bnd : ∀ j, -B ≤ x j) (hr : ∀ j, 0 ≤ r j) (tr : ∀ j, r j ≤ θ)
    (step : ∀ j, r j * x (j+1) ≤ x j) (n j : ℕ) :
    -(θ^n * B) ≤ x j := by
  induction n generalizing j with
  | zero => simpa using bnd j
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (ih (j+1)) (hr j)
    have k := mul_le_mul_of_nonneg_right (tr j) (mul_nonneg (pow_nonneg ht n) hb.le)
    rw [pow_succ]
    linarith only [h, k, step j]

theorem backPositive (x r : ℕ → ℝ) {θ B : ℝ}
    (ht : 0 ≤ θ) (hlt : θ < 1) (hb : 0 < B)
    (bnd : ∀ j, -B ≤ x j) (hr : ∀ j, 0 ≤ r j) (tr : ∀ j, r j ≤ θ)
    (step : ∀ j, r j * x (j+1) < x j) (j : ℕ) :
    0 < x j := by
  have nonneg : 0 ≤ x (j+1) := by
    by_contra! hn
    obtain ⟨n, hp⟩ := exists_pow_lt_of_lt_one (div_pos (neg_pos.mpr hn) hb) hlt
    have m := backLower x r ht hb bnd hr tr (fun i => (step i).le) n (j+1)
    linarith only [m, (lt_div_iff₀ hb).mp hp]
  exact lt_of_le_of_lt (mul_nonneg (hr j) nonneg) (step j)

theorem positiveSecant (x U r F c p : ℕ → ℝ) {θ B : ℝ}
    (ht : 0 ≤ θ) (hlt : θ < 1) (hb : 0 < B)
    (initial : 0 < U 0) (hf : ∀ j, 0 < F j) (hr : ∀ j, 0 ≤ r j)
    (up : ∀ j, U (j+1) = F j + r j * U j)
    (hp : ∀ j, 0 < p j) (hc : ∀ j, 0 ≤ c j) (hθ : ∀ j, c j / p j ≤ θ)
    (bnd : ∀ j, -B ≤ x j)
    (row : ∀ j, p j * x j - c j * x (j+1) = U j)
    (j : ℕ) : 0 < x j := by
  apply backPositive x (fun i => c i / p i) ht hlt hb bnd
    (fun i => div_nonneg (hc i) (hp i).le) hθ _ j
  intro i
  dsimp only
  rw [div_mul_eq_mul_div, div_lt_iff₀ (hp i)]
  linarith only [row i, persists U r F initial hf hr up i]

/- Cubic and quintic terms in the one-step reciprocal expansion with detuning.
   Even monomials are treated by the coordinate correction below. -/
theorem reciprocalPart (k c g a E δ z : ℝ) (hz : z ≠ 0) :
    let h := k/2*δ - g/2*z^2
    let q := c*δ^2 - a*δ*z^2 - E*z^4
    (1 - 2*h - 2*q + 3*h^2) / z^2 =
      (1 - k*δ + (3*k^2/4 - 2*c)*δ^2) / z^2 +
        g + (2*a - 3*g*k/2)*δ + (3*g^2/4 + 2*E)*z^2 := by
  intro h q
  unfold h q
  field_simp
  ring

theorem oddCorrection (u v δ z h p : ℝ) (hz : z ≠ 0) (hh : 1+h ≠ 0) :
    let F := fun x : ℝ => u*x + v*δ/x
    2*F z + F (-z*(1+h)) - p*F z =
    (1-p)*F z - u*z*h + v*δ/z*h/(1+h) := by
  intro F
  unfold F
  field_simp
  ring

theorem criticalSum (W R H : ℕ → ℝ) (g a : ℝ)
    (step : ∀ j, W (j+1) = W j + g + a*(H (j+1) - H j) + R j) (n : ℕ) :
    W n - n*g - a*H n = W 0 - a*H 0 + ∑ j ∈ Finset.range n, R j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, step, Nat.cast_succ]
    linarith only [ih]

theorem compareAffine (X Y u v : ℕ → ℝ) (p q : ℝ)
    (stepX : ∀ i, X (i+1) = p*X i + u i)
    (stepY : ∀ i, Y (i+1) = Y i + v i) (j n : ℕ) :
    X (j+n) - q*Y (j+n) =
    p^n * X j - q*Y j +
      ∑ i ∈ Finset.range n, (p^(n-i-1) * u (j+i) - q*v (j+i)) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', show j+n.succ = j+1+n by omega, ih,
      stepX, stepY, pow_succ]
    have swap (i : ℕ) :
        p ^ (n.succ - (i+1) - 1) * u (j+(i+1)) - q*v (j+(i+1)) =
        p ^ (n-i-1) * u (j+1+i) - q*v (j+1+i) := by
      rw [show n.succ - (i+1) - 1 = n-i-1 by omega, show j+(i+1) = j+1+i by omega]
    simp only [swap, Nat.sub_zero, Nat.succ_sub_one, Nat.add_zero]
    ring

#print axioms reciprocalPart
#print axioms oddCorrection
#print axioms criticalSum
#print axioms compareAffine

/- Exact rescaled forward and backward rows for the diagonal secant. -/
theorem rescaledForward (U F D E r H : ℝ) (hd : D ≠ 0) (he : E ≠ 0)
    (rel : E-r*D = H) :
    (F+r*U)/E = F/E + (1-H/E)*(U/D) := by
  rw [← rel]
  field_simp
  ring

theorem rescaledBackward (U X Y P C : ℝ) (hp : P ≠ 0) (hd : P-C ≠ 0)
    (row : P*X-C*Y=U) :
    X = (1-C/P)*(U/(P-C)) + C/P*Y := by
  rw [← row]
  field_simp
  ring

theorem profileDerivative (u k g f d e : ℝ)
    (ode : d+u*e = (1-k*u-3*g*f^2)*d/2 - k*f/2) :
    -d/2-u*e = (k*u+3*g*f^2)*d/2 + k*f/2 := by
  linarith only [ode]

theorem dampedError (E a : ℕ → ℝ) (M : ℝ) (init : E 0 ≤ M)
    (nonneg : ∀ i, 0 ≤ a i)
    (step : ∀ i, E (i+1) ≤ a i*E i+(1-a i)*M) (n : ℕ) :
    E n ≤ M := by
  induction n with
  | zero => exact init
  | succ n ih =>
    linarith only [step n, mul_le_mul_of_nonneg_left ih (nonneg n)]

#print axioms rescaledForward
#print axioms rescaledBackward
#print axioms profileDerivative
#print axioms dampedError

#print axioms gain
#print axioms finiteGain
#print axioms reachesPositive
#print axioms persists
#print axioms backLower
#print axioms backPositive
#print axioms positiveSecant

end Filter90.Secant90
end
