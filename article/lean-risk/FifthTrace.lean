import FifthBounds

namespace Periodic.FifthTrace
noncomputable section
open Periodic.FifthOrbit Periodic.FifthSeries Periodic.FifthBounds
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

structure Row where
  a : ℤ
  b : ℤ
  l : ℤ
  r : ℤ
  P : ℤ
  T : ℤ
  e : ℤ
  f : ℤ
  g : ℤ
  k : ℤ

def box (u : Row) : Box := ⟨u.a, u.b, u.l, u.r, u.P, u.T⟩

def valid (S : ℤ) (u v : Row) : Bool :=
  let X := S-u.a+v.b
  let Y := S-u.b+v.a
  decide (0 < v.a ∧ v.a ≤ v.b ∧ v.b < u.a ∧ 2*u.b ≤ S ∧
  0 ≤ u.l ∧ 0 ≤ v.l ∧ 0 ≤ v.e ∧ 0 ≤ v.g ∧
  v.a*(S+v.a) ≤ u.a*(S-u.a) ∧ u.b*(S-u.b) ≤ v.b*(S+v.b) ∧
  v.l*(S+2*v.b) ≤ S^2+(S-2*u.b)*u.l ∧
  S^2+(S-2*u.a)*u.r ≤ v.r*(S+2*v.a) ∧
  (v.e+S)*X^2 ≤ S^3 ∧ S^3 ≤ (v.f+S)*Y^2 ∧
  (v.g+(v.r-u.l))*(3*X) ≤ 2*S^2 ∧ 2*S^2 ≤ (v.k+(v.l-u.r))*(3*Y) ∧
  (v.P-u.P)*S ≤ v.e*v.g ∧ v.f*v.k ≤ (v.T-u.T)*S)

def walk (S : ℤ) (u : Row) : List Row → Bool
  | [] => true
  | v::tail => valid S u v && walk S v tail

def last (u : Row) : List Row → Row
  | [] => u
  | v::tail => last v tail

theorem lift (S : ℤ) (u v : Row) (t : valid S u v = true) :
    check S (box u) (box v) v.e v.f v.g v.k := by
  unfold valid at t
  dsimp only at t
  have e := of_decide_eq_true t
  unfold check box
  dsimp only
  exact_mod_cast e

theorem sound {S : ℤ} (p : 0 < S) (u : Row) (l : List Row) (i : ℕ)
    (z : covers S i (box u)) (t : walk S u l = true) :
    covers S (i+l.length) (box (last u l)) := by
  induction l generalizing i u with
  | nil => exact z
  | cons v tail ih =>
    rw [walk,Bool.and_eq_true] at t
    have a := advance (by exact_mod_cast p) z (lift S u v t.1)
    rw [last,List.length_cons,show i+(tail.length+1)=i+1+tail.length by omega]
    exact ih v (i+1) a t.2

theorem conclude {S : ℝ} {i : ℕ} {u : Box}
    (p : 0 < S) (z : covers S i u) :
    u.P/S + (2/3)*(u.a/S) - 22*(u.b/S)^3 ≤ K ∧
    K ≤ u.T/S + (2/3)*(u.b/S) + 22*(u.b/S)^3 := by
  obtain ⟨⟨a,b⟩,_,c,d⟩ := z
  rw [mul_comm] at a b c d
  have L := (div_le_iff₀ p).mpr a
  have U := (le_div_iff₀ p).mpr b
  have U3 := pow_le_pow_left₀ (orbit i).1.le U 3
  have x := (div_le_iff₀ p).mpr c
  have y := (le_div_iff₀ p).mpr d
  obtain ⟨m,n⟩ := abs_le.mp (certificate i)
  constructor <;> linarith

#print axioms lift
#print axioms sound
#print axioms conclude
end
end Periodic.FifthTrace
