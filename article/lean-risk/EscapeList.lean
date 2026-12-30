import EscapeLoop
namespace Periodic.EscapeList
open Finset fwdDiff EscapeNewton EscapeLoop
noncomputable section
set_option maxHeartbeats 1000000

def entries (f : ℕ → ℤ) (n : ℕ) : List ℤ := List.ofFn fun i : Fin n => f i

def differences (l : List ℤ) : List ℤ := List.zipWith (fun a b => b-a) l l.tail

theorem pairwise (f : ℕ → ℤ) (n : ℕ) :
    differences (entries f (n+1)) = entries (Δ_[1] f) n := by
  apply List.ext_getElem
  · simp [entries, differences]
  · intro i hi hi'
    simp [entries, differences, fwdDiff, -List.ofFn_succ]

theorem initial (f : ℕ → ℤ) (n : ℕ) : (entries f (n+1)).headD 0 = f 0 := by
  simp [entries, List.ofFn_succ]

/-- Values, next binomial multiplier, and partial sum after i updates. -/
def scan (s : ℕ) (vals : List ℤ) : ℕ → List ℤ × ℕ × ℤ
  | 0 => (vals, 1, 0)
  | i+1 =>
    let r := scan s vals i
    (differences r.1, r.2.1 * (s-i) / (i+1), r.2.2 + (r.2.1 : ℤ) * r.1.headD 0)

theorem invariant (s : ℕ) (f : ℕ → ℤ) {n i : ℕ} (hi : i ≤ n) :
    scan s (entries f n) i =
      (entries (Δ_[1]^[i] f) (n-i), s.choose i, ∑ r ∈ range i, (s.choose r : ℤ) * Δ_[1]^[r] f 0) := by
  induction i with
  | zero => simp [scan]
  | succ i ih =>
    have h : n-i = n-(i+1)+1 := by omega
    rw [scan, ih (by omega), sum_range_succ]
    simp only [h, pairwise, initial, choose_step, Function.iterate_succ_apply']

theorem scan_exact (s m : ℕ) (f : ℕ → ℤ) :
    (scan s (entries f (m+1)) (m+1)).2.2 = extrapolate m s f := by
  rw [invariant s f le_rfl]
  rfl

def signedJump (X V : ℤ) (P s m : ℕ) : ℤ :=
  let vals := entries (samples X V (2^P) m) (m+1)
  (scan s vals (m+1)).2.2 >>> (m*(P+1))

theorem signed_units (X V : ℤ) (P s m : ℕ) :
    signedJump X V P s m = EscapeJump.units (2^P) m s (samples X V (2^P) m) := by
  dsimp only [signedJump, EscapeJump.units]
  rw [scan_exact, Int.shiftRight_eq_div_pow, Nat.mul_comm m, pow_mul, pow_succ']
  push_cast
  rfl

theorem result_eq (X V : ℤ) (P s m : ℕ) :
    ((2^P + signedJump X V P s m - 1 : ℤ) : ℝ) / (2^P : ℤ) =
      result X V (2^P) m s := by
  rw [signed_units]
  rfl

#print axioms pairwise
#print axioms initial
#print axioms invariant
#print axioms scan_exact
#print axioms signed_units
#print axioms result_eq
end
end Periodic.EscapeList

