import CellTilt
namespace Periodic.RecordFlux
noncomputable section
set_option maxHeartbeats 2400000

/-- Complementarity supplies the interior sign for every retained tap.
    The slack difference is 2v - l - r. -/
theorem cone {l v r D d S s : ℝ}
    (D0 : 0 ≤ D) (d0 : 0 ≤ d) (S0 : 0 ≤ S) (s0 : 0 ≤ s)
    (c : D*S = 0) (e : d*s = 0) (slack : S-s = 2*v-l-r) :
    (D-d)*(2*v-l-r) ≤ 0 := by
  rw [← slack]
  linarith only [c,e,mul_nonneg D0 s0,mul_nonneg d0 S0]

/-- n+1 cells and n interior knots. A,B are moment differences, D
    multiplier differences with endpoint zeros. Both terminal and
    initial heights can vary. -/
structure Data (n : ℕ) where
  v : ℕ → ℝ
  D : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  E : ℕ → ℝ
  left : D 0 = 0
  right : D (n+1) = 0
  init : E 0 = 0
  energy : ∀ j ≤ n, E (j+1) = E j + v j*A j + v (j+1)*B j
  mono : ∀ i j, i ≤ j → j ≤ n+1 → E i ≤ E j
  balance : ∀ j < n, B j + A (j+1) = 2*D (j+1)-D j-D (j+2)
  sign : ∀ j < n, D (j+1)*(2*v (j+1)-v j-v (j+2)) ≤ 0

variable {n : ℕ} (g : Data n)

def flux (i : ℕ) := g.E (i+1) - g.v (i+1)*(g.B i + g.D i) + g.v i*g.D (i+1)
def incoming := g.v 0*(g.A 0 + g.D 1)

theorem step (i : ℕ) (hi : i < n) : flux g (i+1) - flux g i =
    g.D (i+1)*(2*g.v (i+1)-g.v i-g.v (i+2)) := by
  unfold flux
  rw [g.energy (i+1) hi]
  linarith only [congrArg (fun x : ℝ => g.v (i+1)*x) (g.balance i hi)]

theorem dissipate (i : ℕ) (hi : i ≤ n) : flux g i ≤ incoming g := by
  induction i with
  | zero =>
    unfold flux incoming
    rw [g.energy 0 hi,g.init,g.left]
    exact le_of_eq (by ring)
  | succ i ih =>
    linarith only [step g i hi,g.sign i hi,ih (by omega)]

/-- The terminal multiplier appears with a plus sign. -/
theorem endpoints :
    g.E (n+1) ≤ incoming g + g.v (n+1)*(g.B n + g.D n) := by
  have h := dissipate g n le_rfl
  unfold flux at h
  rw [g.right] at h
  linarith only [h]

theorem leftError {w z : ℝ} (common : g.v (n+1) = 0)
    (balance : g.A 0 + g.D 1 = z-w) :
    g.E (n+1) ≤ |w-z| * |g.v 0| := by
  have h := endpoints g
  unfold incoming at h
  rw [common,balance,zero_mul,add_zero] at h
  refine h.trans ((le_abs_self _).trans ?_)
  rw [abs_mul,abs_sub_comm z w,mul_comm]

theorem rightError {p : ℝ} (common : incoming g = 0)
    (height : |g.v (n+1)| ≤ p) (sign : |g.B n| ≤ 1) (dual : |g.D n| ≤ 1/2) :
    g.E (n+1) ≤ 1.5*p := by
  have h := endpoints g
  rw [common,zero_add] at h
  have e : |g.B n + g.D n| ≤ 1.5 := (abs_add_le _ _).trans (by linarith)
  refine h.trans ((le_abs_self _).trans ?_)
  rw [abs_mul,mul_comm (1.5:ℝ)]
  exact mul_le_mul height e (abs_nonneg _) ((abs_nonneg _).trans height)

theorem cut (j : ℕ) (hj : j ≤ n) (drop : g.D j = 0) (next : g.D (j+1) = 0) :
    g.E j ≤ incoming g - g.v j*g.A j := by
  have b := dissipate g j hj
  unfold flux at b
  rw [g.energy j hj,drop,next] at b
  linarith only [b]

/-- Geometric terminal comparison permits an additional nonnegative
    allowance R at the incoming end. -/
theorem propagate (h : ℕ) (hh : h ≤ n) {R : ℝ} (budget : incoming g ≤ R)
    (drop : ∀ j, h ≤ j → j ≤ n+1 → g.D j = 0) (sign : |g.A h| ≤ 1)
    (grow : ∀ j, h ≤ j → j ≤ n → g.v j*g.A j < 0 →
      5/4*|g.v j| < |g.v (j+1)|) :
    g.E h ≤ R + (4/5:ℝ)^(n+1-h)*|g.v (n+1)| := by
  by_cases cheap : g.E h ≤ R
  · exact cheap.trans (le_add_of_nonneg_right (by positivity))
  have adverse (j : ℕ) (lo : h ≤ j) (up : j ≤ n) : g.v j*g.A j < 0 := by
    have a := cut g j up (drop _ lo (by omega)) (drop _ (by omega) (by omega))
    have b := g.mono h j lo (by omega)
    linarith only [a,b,budget,cheap]
  have walk (k : ℕ) (hk : h+k ≤ n+1) :
      |g.v h| ≤ (4/5:ℝ)^k * |g.v (h+k)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      have d := grow (h+k) (by omega) (by omega) (adverse _ (by omega) (by omega))
      rw [pow_succ,mul_assoc,← Nat.add_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left (by linarith only [d]) (by positivity))
  have t := walk (n+1-h) (by omega)
  rw [Nat.add_sub_of_le (by omega : h ≤ n+1)] at t
  have y := cut g h hh (drop _ le_rfl (by omega)) (drop _ (by omega) (by omega))
  have z := neg_le_abs (g.v h*g.A h)
  rw [abs_mul] at z
  linarith only [y,z,mul_le_mul_of_nonneg_left sign (abs_nonneg (g.v h)),budget,t]

/-- Tested cells provide the growth input to propagation. -/
theorem tested (h : ℕ) (hh : h ≤ n) {R : ℝ} (budget : incoming g ≤ R)
    (drop : ∀ j, h ≤ j → j ≤ n+1 → g.D j = 0) (sign : |g.A h| ≤ 1)
    (cells : ∀ j, h ≤ j → j ≤ n → ∃ A Q a b, CellTilt.Data A Q a b ∧
      g.A j = A 0 0 - A (-g.v j) (-g.v (j+1))) :
    g.E h ≤ R + (4/5:ℝ)^(n+1-h)*|g.v (n+1)| := by
  apply propagate g h hh budget drop sign
  intro j lo up bad
  obtain ⟨A,Q,a,b,t,e⟩ := cells j lo up
  rw [e] at bad
  exact (CellTilt.barrier t bad).2

#print axioms cone
#print axioms step
#print axioms dissipate
#print axioms endpoints
#print axioms leftError
#print axioms rightError
#print axioms cut
#print axioms propagate
#print axioms tested
end
end Periodic.RecordFlux
