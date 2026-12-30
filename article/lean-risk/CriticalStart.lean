import CriticalGridSize
import CriticalRate
namespace Periodic.CriticalStart
noncomputable section
open Real Periodic.EscapeExp Periodic.EscapeCut Periodic.CriticalRate
open Periodic.CriticalReverse Periodic.CriticalGridSize
set_option maxHeartbeats 1000000
variable {P : ℕ} {t r : ℝ}

/-- Initial integer at the high-rate end of the reverse loop. -/
def seed (t : ℝ) (P : ℕ) := 2*(numerator (2^(k P)*t) P).toNat

theorem seed_spec (ht : 1 ≤ t) (P : ℕ) :
    (seed t P:ℝ)/2^P = 2*result (2^(k P)*t) P := by
  have he : 0 ≤ 2^(k P)*t := (Nat.cast_nonneg _).trans (alpha ht P)
  have hn : ((numerator (2^(k P)*t) P).toNat:ℝ) = (numerator (2^(k P)*t) P:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (num_pos he P).le
  unfold seed result
  push_cast
  rw [hn, mul_div_assoc]

theorem location (hr : 4/5 ≤ r) (hg : g 0 r = t/4) (n : ℕ) :
    y 0 r (n+2) ≤ 2*exp (2^n*t) ∧ 2*exp (2^n*t) ≤ y 0 r (n+2)+1 := by
  have hb := bounds (v := 0) le_rfl (by norm_num) hr (n+2)
  rwa [hg,pow_add,show (2:ℝ)^n * 2^2 * (t/4) = 2^n*t by ring] at hb

theorem start (ht : 1 ≤ t) (hr : 4/5 ≤ r) (hg : g 0 r = t/4) (hp : 7 ≤ P) :
    y 0 r (k P+2) ≤ (seed t P:ℝ)/2^P ∧
    (seed t P:ℝ)/2^P ≤ exp (10*mesh P)*y 0 r (k P+2) := by
  obtain ⟨a,b⟩ := location hr hg (k P)
  have ha := alpha ht P
  obtain ⟨l,u⟩ := enclosure ((Nat.cast_nonneg _).trans ha) P
  rw [seed_spec ht]
  refine ⟨by linarith,?_⟩
  have h := ample ha
  have hs := mesh_small hp
  have he : 0 ≤ 1+10*mesh P := by have := (mesh_bounds P).1; positivity
  have hy : 0 ≤ y 0 r (k P+2) := by linarith [CriticalRate.floor le_rfl hr (k P+2)]
  have hc := mul_le_mul_of_nonneg_left b he
  have hd := mul_le_mul_of_nonneg_right (add_one_le_exp (10*mesh P)) hy
  linarith only [u,h,hs,hc,hd]

theorem retract (hr : 4/5 ≤ r) (n : ℕ) : root^[n] (y 0 r n) = 1+r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, CriticalRate.succ, root, f,
      show (2:ℝ)*((1+0+y 0 r n ^2)/2)-1 = y 0 r n ^2 by ring,
      sqrt_sq (by linarith [CriticalRate.floor le_rfl hr n])]
    exact ih

theorem recover (hr : 4/5 ≤ r) (n M : ℕ) :
    root^[n+M] (y 0 r n) = 1+CriticalChains.b r M := by
  rw [Nat.add_comm, Function.iterate_add_apply, retract hr]
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [Function.iterate_succ_apply', ih, root, CriticalChains.b,
      show (2:ℝ)*(1+CriticalChains.b r M)-1 = 1+2*CriticalChains.b r M by ring]
    ring

#print axioms seed_spec
#print axioms location
#print axioms start
#print axioms retract
#print axioms recover
end
end Periodic.CriticalStart
