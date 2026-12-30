import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import PhaseGame
namespace Periodic.PhaseFair
open Finset Real PhaseAngle PhaseGame
noncomputable section
set_option maxHeartbeats 1700000
variable {p q s : ℝ} {n : ℕ} {u : ℕ → ℝ}

def H (t x : ℝ) := arctan (t/(1-x))/arctan t-1

/-- The exact finite phase of Theorem 23. Here there are n+1 edges, paper length n+2
and paper t = 2s. This holds down to length three. -/
theorem fair (hs : 0 < s) (hc : chain n (1/2) (1/2) s u) :
    π/arctan (2*s) = (n:ℝ)+3 + ∑ i ∈ range (n+1), H (2*s) (u (i+1)-u i) := by
  obtain ⟨h0,h1,e,a⟩ := hc
  have d : ∀ i < n+1, 0 < den (1/2) (1/2) (u i) (u (i+1)) := by
    intro i hi
    exact lt_of_lt_of_le (by norm_num) (a i hi).1
  have Hsum := (sums (by norm_num) (by norm_num) (by norm_num) hs h0 h1 d e).1
  have hangle (x y : ℝ) : angle (1/2) (1/2) s x y = arctan (2*s/(1-(y-x))) := by
    unfold angle den
    rw [show 2*(1/2:ℝ)*(1/2)+(1/2-1/2)*(x+y)/2-(y-x)/2=(1-(y-x))/2 by ring,
        div_div_eq_mul_div, mul_comm s 2]
  rw [show s/(1/2)=2*s by ring] at Hsum
  have hu : (∑ i ∈ range (n+1), arctan (2*s/(1-(u (i+1)-u i)))/arctan (2*s)) =
      (π-(arctan (2*s)+arctan (2*s)))/arctan (2*s) := by
    rw [← Hsum]
    simp only [hangle]
    simp only [div_eq_mul_inv, ← sum_mul]
  simp only [H,sum_sub_distrib,hu,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hp : 0 < arctan (2*s) := arctan_pos.mpr (by positivity)
  field_simp
  ring

theorem atan_strict (hs : 0 < s) : arctan s < s := by
  simpa only [tan_arctan] using lt_tan (arctan_pos.mpr hs) (arctan_lt_pi_div_two s)

/-- A bias-uniform lower bound on the scaled gap directly from the phase. -/
theorem uniform_gap (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hs : 0 < s) (hc : chain n p q s u) :
    π/(2*(n:ℝ)+3) < s/(p*q) := by
  obtain ⟨h0,h1,e,a⟩ := hc
  have hpos : 0 < p*q/2 := by positivity
  have d i (hi : i < n+1) := hpos.trans_le (a i hi).1
  have Hsum := (sums hp hq hpq hs h0 h1 d e).1
  have hbound (i : ℕ) (hi : i ∈ range (n+1)) :
      angle p q s (u i) (u (i+1)) ≤ s/(p*q/2) := by
    have m := mem_range.mp hi
    exact (atan_strict (div_pos hs (d i m))).le.trans
      (div_le_div_of_nonneg_left hs.le hpos (a i m).1)
  have ht := sum_le_sum hbound
  rw [Hsum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at ht
  rw [div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ)+3)]
  have ef : s/p+s/q+((n:ℝ)+1)*(s/(p*q/2))=s/(p*q)*(2*(n:ℝ)+3) := by
    field_simp
    linarith only [hpq]
  rw [← ef]
  linarith only [ht,atan_strict (div_pos hs hp),atan_strict (div_pos hs hq)]

#print axioms fair
#print axioms atan_strict
#print axioms uniform_gap
end
end Periodic.PhaseFair
