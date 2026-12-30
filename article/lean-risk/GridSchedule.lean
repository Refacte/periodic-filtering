import GridSize
namespace Periodic.GridSchedule
noncomputable section
open GridBudget InverseIteration GridSize
set_option maxHeartbeats 1200000
variable {J D b : ℕ}

theorem lower (J b : ℕ) : 17 ≤ prec J b ∧ b+12 ≤ prec J b ∧
    phase J b+9+(amount J (length J b) (old J b)).size ≤ prec J b := by
  unfold prec
  omega

theorem budget (hp : prec J b ≤ D) (hd : D ≤ old J b) :
    (amount J (length J b) D:ℝ)*unit D < unit (phase J b)/512 ∧
    4*((D:ℝ)+(length J b:ℝ)+32)*unit D < (1/10)/(length J b:ℝ) ∧
    64 * unit D ≤ unit b / 64 := by
  obtain ⟨_,h₂,h₃⟩ := lower J b
  have h := GridBudget.exact (Nat.lt_size_self (amount J (length J b) (old J b))) hd
    (h₃.trans hp)
  exact ⟨h, site h (by unfold length; omega), width (h₂.trans hp)⟩

theorem expanded :
    (amount J (length J b) D:ℝ) =
      2*((J:ℝ)+18*(length J b:ℝ)^3) +
      30*((D:ℝ)+length J b+32)*(length J b:ℝ)^2 + 1000*((J:ℝ)+length J b+1) := by
  unfold amount
  push_cast
  rfl

def good (J b D : ℕ) :=
    17 ≤ D ∧
    (amount J (length J b) D:ℝ)*unit D < unit (phase J b)/512 ∧
    4*((D:ℝ)+(length J b:ℝ)+32)*unit D < (1/10)/(length J b:ℝ) ∧
    64 * unit D ≤ unit b / 64

theorem schedules (hb : 1 ≤ b) (hj : 20 ≤ J) :
    good J b (prec J b) ∧ good J b (old J b) := by
  have hd := reduced hb hj
  have h₁ := (lower J b).1
  exact ⟨⟨h₁,budget le_rfl hd⟩,⟨h₁.trans hd,budget hd le_rfl⟩⟩

theorem need (hj : 20 ≤ J) : unit (phase J b) ≤ (J:ℝ)*unit b/64 := by
  have hs := GridSize.size hj
  have h : 2^(J.size-1) ≤ J := by
    by_contra! a
    have := Nat.size_le.mpr a
    omega
  have h1 : b+6 ≤ J.size-1+phase J b := by unfold phase; omega
  have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) h1
  rw [pow_add,pow_add] at h2
  have h3 := h2.trans (Nat.mul_le_mul_right (2^phase J b) h)
  have h4 : (2:ℝ)^b*2^6 ≤ (J:ℝ) * 2^phase J b := by exact_mod_cast h3
  unfold unit
  field_simp
  linarith only [h4]

#print axioms lower
#print axioms budget
#print axioms expanded
#print axioms schedules
#print axioms need
end
end Periodic.GridSchedule
