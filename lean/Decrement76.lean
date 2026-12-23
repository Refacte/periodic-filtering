import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Finite algebra for the arbitrary-grid improvement estimate. -/
namespace Filter76.Chord
open Finset
noncomputable section
set_option maxHeartbeats 500000

theorem triangular {h l a M : ℝ}
    (hh : 0 < h) (hl : 0 < l) (ha : 0 ≤ a) (hax : a ≤ h)
    (hs : M + a ≤ (h+l)/2) :
    0 ≤ h*l/2 - l*a^2/(h+l) - h*l*M/(h+l) := by
  have hp : 0 < h+l := by linarith
  apply le_of_mul_le_mul_left _ hp
  have h1 : a^2 + h*M ≤ h*(h+l)/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hs hh.le]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hl.le]

theorem start {h l a M : ℝ}
    (hh : 0 < h) (hl : 0 < l) (ha : 0 ≤ a)
    (hM : 0 < M) (hs : M + a ≤ (h+l)/2) :
    (h-a)*l/2 ≤ h*l/2 - l*a^2/(h+l) := by
  have hp : 0 < h+l := by linarith
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hs (mul_nonneg ha hl.le),mul_nonneg (mul_nonneg ha hl.le) hM.le]

theorem interpolate {b u z M I : ℝ} (hI : 0 ≤ I) (hi : I ≤ M)
    (hM : 0 < M) (h0 : z ≤ b) (h1 : 0 ≤ b-u*M) :
    z*(1-I/M) ≤ b-u*I := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hi), mul_nonneg hI h1]

theorem localCharge {h l a M I d c : ℝ}
    (hh : 0 < h) (hl : 0 < l) (ha : 0 ≤ a) (hax : a ≤ h)
    (hM : 0 < M) (hs : M + a ≤ (h+l)/2) (hle : d ≤ l)
    (hI : 0 ≤ I) (hi : I ≤ M)
    (hc : h*l/2 - l*a^2/(h+l) - h*l*I/(h+l) ≤ c) :
    (h-a)*(d/2*(1-I/M)) ≤ c := by
  have hd : (h-a)*(d/2) ≤ (h-a)*l/2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hle)]
  have hz := triangular hh hl ha hax hs
  rw [show h*l*M/(h+l)=h*l/(h+l)*M by ring] at hz
  have hv := interpolate hI hi hM (hd.trans (start hh hl ha hM hs)) hz
  rw [show h*l*I/(h+l)=h*l/(h+l)*I by ring] at hc
  rw [← mul_assoc]
  exact hv.trans hc

theorem nodeSum {ι : Type} (s : Finset ι) (w x c : ι → ℝ) (z : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, x i*z ≤ c i) :
    (∑ i ∈ s, w i*x i)*z ≤ ∑ i ∈ s, w i*c i := by
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc i hi) (hw i hi)

theorem balance {d M P I R : ℝ} (hd : 0 < d) (hm : 0 < M)
    (h : d/(d+2*M)*P*I + (2*M/(d+2*M)*P)*(d/2*(1-I/M)) ≤ R) :
    d*M/(d+2*M)*P ≤ R := by
  apply le_trans _ h
  apply le_of_eq
  field_simp
  ring

theorem largeI {d M P I R : ℝ} (hd : 0 < d) (hm : 0 < M)
    (hp : 0 ≤ P) (hi : M ≤ I) (h : d/(d+2*M)*P*I ≤ R) :
    d*M/(d+2*M)*P ≤ R := by
  apply le_trans _ h
  rw [show d*M/(d+2*M)*P=d/(d+2*M)*P*M by ring]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

theorem split {a b e p j : ℝ} (h₁ : a ≤ j) (h₂ : j + p/2 ≤ b)
    (h₃ : 0 < p) (h₄ : |e-j| ≤ p/10) :
    a ≤ e+p/5 ∧ e+p/5 < b := by
  obtain ⟨h,h'⟩ := abs_le.mp h₄
  constructor <;> linarith

theorem five {S t r : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ t) (hu : t ≤ 14/125)
    (hr : r = t^2)
    (h : r ≥ 2*((8/7)*t)*S-((8/7)*t)^2*(1/2+2*S))
    (hz : t = 0 → S = 0) : 6*S ≤ 5*t := by
  rcases ht.eq_or_lt with he|he
  · rw [hz he.symm, ← he]; norm_num
  apply le_of_mul_le_mul_left _ he
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg ht hs)]

#print axioms triangular
#print axioms start
#print axioms interpolate
#print axioms localCharge
#print axioms nodeSum
#print axioms balance
#print axioms largeI
#print axioms split
#print axioms five
end
end Filter76.Chord
