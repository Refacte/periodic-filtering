import CriticalAtanh
namespace Periodic.CriticalLogFloor
open Finset CriticalAtanh
noncomputable section
set_option maxHeartbeats 1200000
variable {A B : ℤ}

/-- Integer variables of the logarithm loop after j iterations. -/
def loop (u v : ℤ) (P : ℕ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (u, v, 0)
  | j+1 =>
    let q := loop u v P j
    (q.1*u*u, q.2.1*v*v,
      q.2.2 + (q.1 <<< (P+1)) / ((2*(j:ℤ)+1)*q.2.1))

def logFloor (A B : ℤ) (P : ℕ) : ℤ := (loop (A-B) (A+B) P P).2.2

theorem term {u v : ℤ} (hv : 0 < v) (P j : ℕ) :
    (u^(2*j+1) <<< (P+1)) / ((2*(j:ℤ)+1)*v^(2*j+1)) =
      ⌊2*summand ((u:ℝ)/v) j * 2^P⌋ := by
  let w := 2*summand ((u:ℝ)/v) j * 2^P
  have he : w * (((2*(j:ℤ)+1)*v^(2*j+1):ℤ):ℝ) = ((u^(2*j+1) <<< (P+1):ℤ):ℝ) := by
    unfold w summand
    rw [Int.shiftLeft_eq]
    push_cast
    rw [div_pow, pow_succ _ P]
    field_simp
  have h := Int.mul_cast_floor_div_cancel_of_pos
    (by positivity : (0:ℤ) < (2*(j:ℤ)+1)*v^(2*j+1)) w
  rw [he, Int.floor_intCast] at h
  exact h

theorem invariant {u v : ℤ} (hv : 0 < v) (P n : ℕ) :
    loop u v P n = (u^(2*n+1), v^(2*n+1),
      ∑ j ∈ range n, ⌊2*summand ((u:ℝ)/v) j * 2^P⌋) := by
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    rw [loop, ih, sum_range_succ]
    simp only [term hv]
    simp only [show 2*(n+1)+1 = (2*n+1)+2 by omega, pow_add]
    congr 1
    · ring
    · congr 1
      ring

/-- The result is independent of any common positive integer factor,
    so the identity also holds for the reduced fraction. -/
theorem exact (ha : 0 < A) (hb : 0 < B) (P : ℕ) :
    logFloor A B P = units ((A:ℝ)/B) P := by
  have h : ratio ((A:ℝ)/B) = ((A-B:ℤ):ℝ)/(A+B:ℤ) := by
    unfold ratio
    push_cast
    field_simp
  unfold logFloor units
  rw [invariant (by positivity : 0 < A+B), h]

#print axioms term
#print axioms invariant
#print axioms exact
end
end Periodic.CriticalLogFloor

