import GridBudget
import Mathlib.Data.Nat.Size
namespace Periodic.GridSize
noncomputable section
open GridBudget InverseIteration
set_option maxHeartbeats 1200000
variable {J N D p b : ℕ}

def old (J b : ℕ) := b+2*J.size+8*(b+J.size).size+70
def phase (J b : ℕ) := max 1 (b+7-J.size)
def length (J b : ℕ) := 10*((phase J b+13)/2)
def prec (J b : ℕ) :=
  max 17 (max (b+12) (phase J b+9+(amount J (length J b) (old J b)).size))

theorem size (hj : 20 ≤ J) : 5 ≤ J.size := by
  by_contra! h
  have hf := Nat.size_le.mp (by omega : J.size ≤ 4)
  norm_num at hf
  omega

theorem bound (hb : 1 ≤ b) (hj : 20 ≤ J) :
    old J b + length J b + 32 ≤ 128*(b+J.size) := by
  have h := size hj
  have h' : (b+J.size).size ≤ b+J.size := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold old length phase
  omega

theorem amount_upper (J N D : ℕ) :
    amount J N D ≤ 2048*(J+1)*(D+N+32)^3 := by
  unfold amount
  ring_nf
  omega

theorem exponent (hb : 1 ≤ b) (hj : 20 ≤ J) :
    (amount J (length J b) (old J b)).size ≤ 33+J.size+3*(b+J.size).size := by
  apply Nat.size_le.mpr
  have h₁ : J+1 ≤ 2^J.size := Nat.lt_size_self J
  have h₂ := bound hb hj
  have h₃ := Nat.lt_size_self (b+J.size)
  calc
    _ ≤ _ := amount_upper J (length J b) (old J b)
    _ ≤ 2048 * 2^J.size * (128 * 2^(b+J.size).size)^3 := by
      have h₄ := h₂.trans (Nat.mul_le_mul_left 128 h₃.le)
      gcongr
    _ = 2^(32+J.size+3*(b+J.size).size) := by
      rw [pow_add,pow_add,Nat.mul_comm 3,pow_mul]
      ring
    _ < 2^(33+J.size+3*(b+J.size).size) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)

theorem reduced (hb : 1 ≤ b) (hj : 20 ≤ J) : prec J b ≤ old J b := by
  have h := size hj
  have h' := exponent hb hj
  unfold prec phase
  have hh : phase J b ≤ b+2 := by unfold phase; omega
  unfold old at *
  omega

#print axioms size
#print axioms bound
#print axioms amount_upper
#print axioms exponent
#print axioms reduced
end
end Periodic.GridSize
