import FifthSeries

namespace Periodic.FifthBounds
noncomputable section
open Finset Periodic.FifthOrbit Periodic.FifthSeries
set_option maxHeartbeats 1500000

/-- All variables in a record are in scaled units. -/
structure Box where
  a : ℝ
  b : ℝ
  l : ℝ
  r : ℝ
  P : ℝ
  T : ℝ

def covers (S : ℝ) (i : ℕ) (u : Box) : Prop :=
  (u.a ≤ S*h i ∧ S*h i ≤ u.b) ∧
  (u.l ≤ S*s i ∧ S*s i ≤ u.r) ∧
  (u.P ≤ S*(∑ j ∈ range i, term j) ∧ S*(∑ j ∈ range i, term j) ≤ u.T)

/-- Outward bounds on one cell, expressed without division.
The letters e,f enclose the first factor, g,k the second one. -/
def check (S : ℝ) (u v : Box) (e f g k : ℝ) : Prop :=
  let X := S-u.a+v.b
  let Y := S-u.b+v.a
  0 < v.a ∧ v.a ≤ v.b ∧ v.b < u.a ∧ 2*u.b ≤ S ∧
  0 ≤ u.l ∧ 0 ≤ v.l ∧ 0 ≤ e ∧ 0 ≤ g ∧
  v.a*(S+v.a) ≤ u.a*(S-u.a) ∧ u.b*(S-u.b) ≤ v.b*(S+v.b) ∧
  v.l*(S+2*v.b) ≤ S^2+(S-2*u.b)*u.l ∧
  S^2+(S-2*u.a)*u.r ≤ v.r*(S+2*v.a) ∧
  (e+S)*X^2 ≤ S^3 ∧ S^3 ≤ (f+S)*Y^2 ∧
  (g+(v.r-u.l))*(3*X) ≤ 2*S^2 ∧ 2*S^2 ≤ (k+(v.l-u.r))*(3*Y) ∧
  (v.P-u.P)*S ≤ e*g ∧ f*k ≤ (v.T-u.T)*S

variable {S : ℝ} {u v : Box} {e f g k : ℝ} {i : ℕ}

theorem height (p : 0 < S) (z : covers S i u) (w : check S u v e f g k) :
    v.a ≤ S*h (i+1) ∧ S*h (i+1) ≤ v.b := by
  obtain ⟨⟨a,b⟩,_⟩ := z
  obtain ⟨c,I,_,d,_,_,_,_,l,r,_⟩ := w
  have A : u.a ≤ u.b := a.trans b
  have H : 0 < S*h (i+1) := mul_pos p (orbit _).1
  have E : S*h (i+1)*(S+S*h (i+1)) = S*h i*(S-S*h i) := by
    have t := (orbit i).2.2
    unfold delta at t
    linear_combination -S^2 * t
  have upper : S*h (i+1)*(S+S*h (i+1)) ≤ v.b*(S+v.b) := by
    rw [E]
    apply le_trans _ r
    linarith only [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ S-u.b-S*h i by linarith only [d,b])]
  have lower : v.a*(S+v.a) ≤ S*h (i+1)*(S+S*h (i+1)) := by
    rw [E]
    apply l.trans
    linarith only [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ S-u.a-S*h i by linarith only [d,a,b])]
  constructor
  · by_contra! t
    linarith only [lower,mul_pos (sub_pos.mpr t) (show 0 < S+v.a+S*h (i+1) by linarith only [p,c,H])]
  · have n : 0 ≤ v.b := c.le.trans I
    by_contra! t
    linarith only [upper,mul_pos (sub_pos.mpr t) (show 0 < S+v.b+S*h (i+1) by linarith only [p,n,H])]

theorem derivative (p : 0 < S) (z : covers S i u) (w : check S u v e f g k) :
    v.l ≤ S*s (i+1) ∧ S*s (i+1) ≤ v.r := by
  obtain ⟨c,d⟩ := height p z w
  obtain ⟨⟨a,b⟩,⟨l,r⟩,_⟩ := z
  obtain ⟨C,_,_,B,L,V,_,_,_,_,E,F,_⟩ := w
  have E0 : S*s (i+1)*(S+2*(S*h (i+1))) = S^2+(S-2*(S*h i))*(S*s i) := by
    linear_combination S^2 * sensitivity i
  have E1 : (S-2*u.b)*u.l ≤ (S-2*(S*h i))*(S*s i) :=
    mul_le_mul (by linarith) l L (by linarith)
  have E2 : (S-2*(S*h i))*(S*s i) ≤ (S-2*u.a)*u.r :=
    mul_le_mul (by linarith) r (by linarith) (by linarith)
  have Y : v.l ≤ S*s (i+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < S+2*(S*h (i+1)) by linarith)
    linarith only [E,E0,E1,mul_le_mul_of_nonneg_left d V]
  refine ⟨Y, ?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < S+2*v.a by linarith)
  linarith only [F,E0,E2,mul_le_mul_of_nonneg_left c (V.trans Y)]

theorem scaled (p : 0 < S) (z : covers S i u) (w : check S u v e f g k) :
    e*g ≤ (S*term i)*S ∧ (S*term i)*S ≤ f*k := by
  obtain ⟨c,d⟩ := height p z w
  obtain ⟨m,n⟩ := derivative p z w
  obtain ⟨⟨a,b⟩,⟨l,r⟩,_⟩ := z
  obtain ⟨C,_,_,B,_,_,e0,g0,_,_,_,_,E,F,G,H,_⟩ := w
  let X := S-u.a+v.b
  let Y := S-u.b+v.a
  let Z := S*(1-delta i)
  let D := S*((1-delta i)⁻¹^2-1)
  let R := S*(2/(3*(1-delta i)))
  let A := S*(2/(3*(1-delta i))-(s (i+1)-s i))
  have Y0 : 0 < Y := by unfold Y; linarith
  have YZ : Y ≤ Z := by unfold Y Z delta; linarith
  have ZX : Z ≤ X := by unfold X Z delta; linarith
  have Z0 := Y0.trans_le YZ
  have X0 := Z0.trans_le ZX
  have pos : 0 < 1-delta i := by linarith [(increments i).2]
  have DE : (D+S)*Z^2 = S^3 := by
    unfold D Z
    field_simp
    ring
  have RE : R*(3*Z) = 2*S^2 := by
    unfold R Z
    field_simp
  have RL : R-(S*s (i+1)-S*s i) = A := by unfold R A; ring
  have dl : e ≤ D := by
    have h1 : (e+S)*Z^2 ≤ (e+S)*X^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Z0.le ZX 2) (add_nonneg e0 p.le)
    have h2 : (e+S)*Z^2 ≤ (D+S)*Z^2 := h1.trans (E.trans_eq DE.symm)
    linarith only [le_of_mul_le_mul_right h2 (pow_pos Z0 2)]
  have du : D ≤ f := by
    have h1 : (D+S)*Y^2 ≤ (D+S)*Z^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Y0.le YZ 2) (add_nonneg (e0.trans dl) p.le)
    have h2 : (D+S)*Y^2 ≤ (f+S)*Y^2 := h1.trans (DE.le.trans F)
    linarith only [le_of_mul_le_mul_right h2 (pow_pos Y0 2)]
  have RP : 0 ≤ R := by unfold R; positivity
  have gl : g ≤ A := by
    have h1 : R*(3*Z) ≤ R*(3*X) :=
      mul_le_mul_of_nonneg_left (by linarith only [ZX]) RP
    have h2 : (g+(v.r-u.l))*(3*X) ≤ R*(3*X) := G.trans (RE.ge.trans h1)
    linarith only [n,l,RL,le_of_mul_le_mul_right h2 (show 0 < 3*X by linarith only [X0])]
  have gu : A ≤ k := by
    have h1 : R*(3*Y) ≤ R*(3*Z) :=
      mul_le_mul_of_nonneg_left (by linarith only [YZ]) RP
    have h2 : R*(3*Y) ≤ (k+(v.l-u.r))*(3*Y) := h1.trans (RE.le.trans H)
    linarith only [m,r,RL,le_of_mul_le_mul_right h2 (show 0 < 3*Y by linarith only [Y0])]
  have eq : S*term i*S = D*A := by unfold term D A; ring
  rw [eq]
  exact ⟨mul_le_mul dl gl g0 (e0.trans dl),
    mul_le_mul du gu (g0.trans gl) ((e0.trans dl).trans du)⟩

theorem advance (p : 0 < S) (z : covers S i u) (w : check S u v e f g k) :
    covers S (i+1) v := by
  obtain ⟨a,b⟩ := scaled p z w
  refine ⟨height p z w, derivative p z w, ?_⟩
  obtain ⟨_,_,L,U⟩ := z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,E,F⟩ := w
  rw [sum_range_succ]
  constructor
  · linarith only [L,le_of_mul_le_mul_right (E.trans a) p]
  · linarith only [U,le_of_mul_le_mul_right (b.trans F) p]

#print axioms height
#print axioms derivative
#print axioms scaled
#print axioms advance
end
end Periodic.FifthBounds
