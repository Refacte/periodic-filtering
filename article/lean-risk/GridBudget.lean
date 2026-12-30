import InverseIteration
namespace Periodic.GridBudget
noncomputable section
open InverseIteration
set_option maxHeartbeats 1200000
variable {J N D D₀ p b e : ℕ}

def amount (J N D : ℕ) :=
  2*(J+18*N^3)+30*(D+N+32)*N^2+1000*(J+N+1)

theorem mono (h : D ≤ D₀) : amount J N D ≤ amount J N D₀ := by
  unfold amount
  gcongr

theorem exact (he : amount J N D₀ < 2^e) (hd : D ≤ D₀) (hp : p+9+e ≤ D) :
    (amount J N D:ℝ)*unit D < unit p/512 := by
  have ht : amount J N D * (2^p*512) < 2^D := by
    have hm : amount J N D < 2^e := lt_of_le_of_lt (mono hd) he
    calc
      _ < 2^e * (2^p*512) := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ = 2^(p+9+e) := by rw [pow_add,pow_add]; ring
      _ ≤ 2^D := Nat.pow_le_pow_right (by decide) hp
  have hu : (amount J N D:ℝ) * (2^p*512) < (2:ℝ)^D := by exact_mod_cast ht
  unfold unit
  field_simp
  linarith only [hu]

theorem width (hb : b+12 ≤ D) : 64 * unit D ≤ unit b / 64 := by
  have ht : (2:ℝ)^(b+12) ≤ 2^D := by gcongr; norm_num
  rw [pow_add] at ht
  unfold unit
  field_simp
  linarith only [ht]

theorem site (h : (amount J N D:ℝ)*unit D < unit p/512) (hn : 1 ≤ N) :
    4*((D:ℝ)+N+32)*unit D < (1/10)/(N:ℝ) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  have hu : (30:ℝ)*(D+N+32)*N ≤ amount J N D := by
    have g : 30*(D+N+32)*N ≤ amount J N D := by
      have ht := Nat.mul_le_mul_left (30*(D+N+32)) (Nat.le_self_pow (by decide : 2 ≠ 0) N)
      unfold amount
      omega
    exact_mod_cast g
  have hx := mul_le_mul_of_nonneg_right hu (unit_pos D).le
  apply (lt_div_iff₀ hn0).mpr
  linarith only [hx,h,unit_le p]

#print axioms mono
#print axioms exact
#print axioms width
#print axioms site
end
end Periodic.GridBudget
