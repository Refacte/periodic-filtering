import EscapeExp
namespace Periodic.EscapeRegister
noncomputable section
open Real Periodic.EscapeSeries Periodic.EscapeHorner Periodic.EscapeExp
set_option maxHeartbeats 1000000
variable {H A z : ℤ} {D : ℕ} {a x : ℝ}

/-- The accumulator partway down the loop, stopping when r updates remain.
The initial index is r+n. -/
def prefixValue (H A : ℤ) (r : ℕ) : ℕ → ℤ → ℤ
  | 0, z => z
  | n+1, z => prefixValue H A r n (step H A (r+n) z)

theorem resume (H A : ℤ) (r n : ℕ) (z : ℤ) :
    roll H A (r+n) z = roll H A r (prefixValue H A r n z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, roll, prefixValue, ih]

/-- Starting higher in the denominator sequence cannot increase the
accumulation bound. This controls every state, even after the first update. -/
theorem prefix_bound (hH : 0 < H) (hx : 0 ≤ x) (hA : (A:ℝ)/H = x)
    (r n : ℕ) (z : ℤ) (hz : 0 ≤ (z:ℝ)/H) :
    0 ≤ (prefixValue H A r n z:ℝ)/H ∧
    (prefixValue H A r n z:ℝ)/H ≤ expNear n x (z/H) + partialSum x n * (1/H) := by
  induction n generalizing z with
  | zero => simpa [prefixValue, partialSum] using hz
  | succ n ih =>
    obtain ⟨u,v⟩ := remainder A z hH (r+n)
    rw [hA] at u v
    have hp : 0 ≤ 1+x/((↑(r+n : ℕ):ℝ)+1)*(z/H) := by positivity
    have hstep := hp.trans (sub_nonneg.mp u)
    obtain ⟨ha,hb⟩ := ih _ hstep
    have hden : x/((↑(r+n : ℕ):ℝ)+1) ≤ x/(n+1) := by
      apply div_le_div_of_nonneg_left hx (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) r]
    have hs : (step H A (r+n) z:ℝ)/H - (1+x/(n+1)*(z/H)) ≤ 1/H := by
      linarith only [v,mul_le_mul_of_nonneg_right hden hz]
    rw [prefixValue, expNear_succ, increment]
    refine ⟨ha,?_⟩
    have he := expNear_sub n x ((step H A (r+n) z:ℝ)/H) (1+x/(n+1)*(z/H))
    have hnn : 0 ≤ x^n/(n.factorial:ℝ) := by positivity
    linarith only [hb, he, mul_le_mul_of_nonneg_left hs hnn]

theorem prefix_estimate (hH : 0 < H) (hx : 0 ≤ x) (hA : (A:ℝ)/H = x) (r n : ℕ) :
    0 ≤ (prefixValue H A r n H:ℝ)/H ∧
    (prefixValue H A r n H:ℝ)/H ≤ exp x * (1+1/H) := by
  obtain ⟨a,b⟩ := prefix_bound hH hx hA r n H (by positivity)
  rw [div_self (by positivity : (H:ℝ) ≠ 0), unit_value] at b
  refine ⟨a,?_⟩
  linarith [partial_le hx (n+1), mul_le_mul_of_nonneg_right (partial_le hx n)
    (by positivity : (0:ℝ) ≤ 1/H)]

theorem argument_bound (ha : a ≤ 2*D) : argument a D ≤ 2*(D:ℝ)+1 := by
  linarith [(shift a D).2, (mesh_bounds D).2]

theorem degree_bound (ha : a ≤ 2*D) : degree a D ≤ 16*D+8 := by
  have hc : ⌈argument a D⌉₊ ≤ 2*D+1 := Nat.ceil_le.mpr (by push_cast; exact argument_bound ha)
  unfold degree
  omega

theorem growth_bound (ha : a ≤ 2*D) : exp (argument a D) ≤ 2^(4*D+2) := by
  have h : (8:ℝ)*(argument a D/4) ≤ ((4*D+2:ℕ):ℝ) := by
    push_cast
    linarith [argument_bound ha]
  simpa only [show (4:ℝ)*(argument a D/4) = argument a D by ring] using major h

/-- Explicit register bound on every integer accumulator in the routine.
Only the number of bits in x and the index set depend on the calling branch. -/
theorem register (ha : 0 ≤ a) (ha' : a ≤ 2*D) (r n : ℕ) :
    0 ≤ prefixValue (2^D) (initial a D) r n (2^D) ∧
    prefixValue (2^D) (initial a D) r n (2^D) ≤ (2:ℤ)^(5*D+3) := by
  have hx := ha.trans (shift a D).1
  have hH : (0:ℤ) < 2^D := by positivity
  obtain ⟨l,u⟩ := prefix_estimate (A := initial a D) hH hx (by
    push_cast
    rfl) r n
  push_cast at l u
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^D), zero_mul] at l
  have hu : 1+(1:ℝ)/2^D ≤ 2 := by
    have hd := (mesh_bounds D).2
    unfold mesh at hd
    linarith
  have h := u.trans (mul_le_mul (growth_bound ha') hu (by positivity) (by positivity))
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^D), ← pow_succ, ← pow_add,
    show (4*D+2+1)+D = 5*D+3 by omega] at h
  constructor
  · exact_mod_cast l
  · exact_mod_cast h

#print axioms resume
#print axioms prefix_bound
#print axioms prefix_estimate
#print axioms argument_bound
#print axioms degree_bound
#print axioms growth_bound
#print axioms register
end
end Periodic.EscapeRegister
