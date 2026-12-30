import EscapeRound
namespace Periodic.EscapeOrdinary
noncomputable section
open Periodic.EscapeOrbit Periodic.EscapeRound
set_option maxHeartbeats 1000000
variable {M : ℕ} {x v δ y : ℝ} {j i : ℕ}

/-- The unaccelerated integer update in the coordinate X = M(Y−1). -/
def step (X : ℤ) (V M : ℕ) : ℤ :=
  X + (X*X+(V:ℤ)*M)/(2*M)

theorem step_bound (X : ℤ) (V : ℕ) (hM : 0 < M) :
    f ((V:ℝ)/M) ((X:ℝ)/M+1)-1/M < (step X V M : ℝ)/M+1 ∧
    (step X V M : ℝ)/M+1 ≤ f ((V:ℝ)/M) ((X:ℝ)/M+1) := by
  let N := X*X+(V:ℤ)*M
  have hd : 0 < 2*(M:ℤ) := by positivity
  have hl : N < (N/(2*M)+1)*(2*M) := by
    linarith [Int.emod_lt_of_pos N hd, Int.emod_add_mul_ediv N (2*M)]
  have hu := Int.ediv_mul_le N hd.ne'
  have hl' : (X:ℝ)*X+V*M < (((N/(2*M):ℤ):ℝ)+1)*(2*M) := by
    exact_mod_cast hl
  have hu' : ((N/(2*M):ℤ):ℝ)*(2*M) ≤ (X:ℝ)*X+V*M := by
    exact_mod_cast hu
  have he : (step X V M : ℝ) = X + ((N/(2*M):ℤ):ℝ) := Int.cast_add _ _
  rw [he, f]
  constructor <;> field_simp <;> linarith

theorem ordinary_shadow (X : ℤ) (V : ℕ) (hM : 0 < M)
    (hv : 6*(1/(M:ℝ)) ≤ (V:ℝ)/M)
    (ha : yval ((V:ℝ)/M-6*(1/M)) i ≤ (X:ℝ)/M+1)
    (hb : (X:ℝ)/M+1 ≤ yval ((V:ℝ)/M) i) :
    yval ((V:ℝ)/M-6*(1/M)) (i+1) ≤ (step X V M : ℝ)/M+1 ∧
    (step X V M : ℝ)/M+1 ≤ yval ((V:ℝ)/M) (i+1) := by
  obtain ⟨a,b⟩ := step_bound X V hM
  apply Periodic.EscapeShadow.block (l := 0) hv (by positivity) ha hb _ b
  change f _ _ - 3*(1/(M:ℝ)) ≤ _
  linarith [show 0 ≤ 1/(M:ℝ) by positivity]

/-- Lower estimate for an arbitrary exact block. -/
theorem advance (v x : ℝ) (j : ℕ) :
    x+j*v/2 ≤ (f v)^[j] x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', f, Nat.cast_succ]
    nlinarith [sq_nonneg ((f v)^[j] x - 1)]

/-- Rounded blocks retain at least one seventh of the exact advance. -/
theorem fraction (hδ : 0 < δ) (hv : 7*δ ≤ v)
    (hy : (f v)^[j+1] x - 3*δ ≤ y) :
    ((f v)^[j+1] x-x)/7 ≤ y-x ∧ x < y := by
  have h := advance v x (j+1)
  rw [Nat.cast_succ] at h
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (show 0 ≤ v by linarith)]

#print axioms step_bound
#print axioms ordinary_shadow
#print axioms advance
#print axioms fraction
end
end Periodic.EscapeOrdinary
