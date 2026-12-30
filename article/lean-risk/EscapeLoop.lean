import EscapeFold
import EscapeJump
namespace Periodic.EscapeLoop
open Finset EscapeOrbit EscapeNewton EscapeTable EscapeRound EscapeFold
noncomputable section
set_option maxHeartbeats 1000000

/-- One update to entry n+1 of the retained coefficients. -/
def write (V M : ℤ) (n : ℕ) (C : ℕ → ℤ) : ℕ → ℤ :=
  fun i => if i = n+1 then C (n+1) + folded C n + (if n = 0 then V*M else 0) else C i

/-- Sweep from the highest retained coefficient down to order one. -/
def sweep (V M : ℤ) : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, C => C
  | n+1, C => sweep V M n (write V M n C)

def row (X V M : ℤ) (m : ℕ) : ℕ → ℕ → ℤ
  | 0 => fun i => if i = 0 then X else 0
  | j+1 => sweep V M m (row X V M m j)

/-- No data are generated beyond the m+1 interpolation times. -/
def samples (X V M : ℤ) (m t : ℕ) : ℤ :=
  if t ≤ m then horner (row X V M m t) (2*M) m else 0

variable {X V M : ℤ} {m i j R k : ℕ} {x v : ℝ}

theorem untouched (V M : ℤ) (C : ℕ → ℤ) (hi : m < i) : sweep V M m C i = C i := by
  induction m generalizing C with
  | zero => rfl
  | succ m ih =>
    rw [sweep, ih _ (by omega), write, if_neg (by omega)]

theorem sweep_correct {C : ℕ → ℤ} (hc : ∀ r ≤ m, C r = states X V M j r)
    (hi : i ≤ m) : sweep V M m C i = states X V M (j+1) i := by
  induction m generalizing C i with
  | zero =>
    have h : i = 0 := by omega
    subst i
    rw [sweep, hc 0 le_rfl]
    exact ((integer_rows X V M).first j).trans ((integer_rows X V M).first (j+1)).symm
  | succ m ih =>
    rw [sweep]
    rcases hi.eq_or_lt with h|h
    · subst i
      rw [untouched V M _ (Nat.lt_succ_self _), write, if_pos rfl, EscapeFold.update,
        hc (m+1) le_rfl]
      have hf : folded C m = folded (states X V M j) m := by
        rw [convolution, convolution]
        apply sum_congr rfl
        intro r hr
        have := mem_range.mp hr
        rw [hc r (by omega), hc (m-r) (by omega)]
      rw [hf]
    · apply ih _ (by omega)
      intro r hr
      rw [write, if_neg (by omega), hc r (by omega)]

theorem row_correct (X V M : ℤ) (m j : ℕ) (i : ℕ) (hi : i ≤ m) :
    row X V M m j i = states X V M j i := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [row]
    exact sweep_correct ih hi

theorem input_table (X V M : ℤ) (m : ℕ) :
    ∀ t ≤ m, samples X V M m t = numerator X V M m t := by
  intro t ht
  rw [samples, if_pos ht, ← packed, horner_exact, horner_exact]
  apply sum_congr rfl
  intro i hi
  rw [row_correct X V M m t i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem extrapolated (X V M : ℤ) (m j : ℕ) :
    extrapolate m j (samples X V M m) = numerator X V M m j :=
  integer_exact X V M (input_table X V M m) j

def result (X V M : ℤ) (m j : ℕ) : ℝ :=
  EscapeJump.output M m j (samples X V M m)

theorem shadow (hM : 0 < M) (hX : (X:ℝ) = M*x) (hV : (V:ℝ) = M*v)
    (hv : 6*(1/(M:ℝ)) ≤ v) (hv' : v ≤ (R*(1/(M:ℝ)))^2) (hx : |x| ≤ R*(1/(M:ℝ)))
    (hk : 0 < k) (h : 4*2^k*(R*(1/(M:ℝ)))*(↑(j+1 : ℕ)) ≤ 1)
    (ha : yval (v-6*(1/(M:ℝ))) i ≤ x+1) (hb : x+1 ≤ yval v i) :
    yval (v-6*(1/(M:ℝ))) (i+j+1) ≤ result X V M (depth R k) (j+1) ∧
    result X V M (depth R k) (j+1) ≤ yval v (i+j+1) :=
  EscapeJump.shadow hM hX hV (input_table X V M _) hv hv' hx hk h ha hb

#print axioms untouched
#print axioms sweep_correct
#print axioms row_correct
#print axioms input_table
#print axioms extrapolated
#print axioms shadow
end
end Periodic.EscapeLoop

