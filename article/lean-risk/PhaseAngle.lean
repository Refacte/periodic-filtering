import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import PhaseCell
namespace Periodic.PhaseAngle
open Finset Real
noncomputable section
set_option maxHeartbeats 1700000
variable {x y p q s a : ℝ} {m : ℕ} {u : ℕ → ℝ}

/-- The centered denominator is q times the left correction plus p times
the complement of the right correction. -/
def den (p q x y : ℝ) := 2*p*q+(q-p)*(x+y)/2-(y-x)/2

def logCell (p q x y : ℝ) := log ((2*p*q+q*(x+y))/(2*p*q-p*(x+y)))

def angle (p q s x y : ℝ) := arctan (s/den p q x y)

def excess (p q s C D x y : ℝ) := C*(angle p q s x y / s)+D*logCell p q x y-1

/-- Positivity of the dot product puts the difference in the principal branch. -/
theorem difference (hs : 0 < s) (h : x < y) (ha : 0 < a)
    (e : s^2+x*y=a*(y-x)) :
    arctan (y/s)-arctan (x/s)=arctan (s/a) := by
  have hv : 0 < s^2+x*y := e.symm ▸ mul_pos ha (sub_pos.mpr h)
  have le : y/s * -(x/s) < 1 := by
    rw [← neg_div, div_mul_div_comm, div_lt_iff₀ (mul_pos hs hs)]
    nlinarith
  rw [sub_eq_add_neg, ← arctan_neg, arctan_add le]
  congr 1
  have ht : 0 < 1-y/s * -(x/s) := sub_pos.mpr le
  rw [div_eq_div_iff ht.ne' ha.ne']
  field_simp
  nlinarith only [e]

theorem single (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (ha : 0 < den p q x y) (e : 2*p*q*(y-x) = s^2+q*x^2+p*y^2) :
    angle p q s x y = arctan (y/s)-arctan (x/s) ∧
    logCell p q x y = log (s^2+y^2)-log (s^2+x^2) := by
  have hd : 0 < y-x := by
    apply pos_of_mul_pos_right _ (by positivity : 0 ≤ 2*p*q)
    rw [e]
    positivity
  obtain ⟨hx,hy,he⟩ := PhaseCell.factors hpq e
  refine ⟨(difference hs (sub_pos.mp hd) ha he).symm,?_⟩
  unfold logCell
  rw [← Real.log_div (by positivity : s^2+y^2 ≠ 0) (by positivity : s^2+x^2 ≠ 0), hx, hy,
      mul_div_mul_right _ _ hd.ne']

theorem endpoint (hp : 0 < p) (hs : 0 < s) :
    arctan (p/s) = π/2-arctan (s/p) := by
  simpa only [inv_div] using arctan_inv_of_pos (div_pos hs hp)

theorem sums (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hu : u 0 = -p) (hv : u m = q)
    (ha : ∀ i < m, 0 < den p q (u i) (u (i+1)))
    (e : ∀ i < m, 2*p*q*(u (i+1)-u i) = s^2+q*(u i)^2+p*(u (i+1))^2) :
    (∑ i ∈ range m, angle p q s (u i) (u (i+1))) = π-(arctan (s/p)+arctan (s/q)) ∧
    (∑ i ∈ range m, logCell p q (u i) (u (i+1))) = log ((s^2+q^2)/(s^2+p^2)) := by
  have H i (hi : i < m) := single hp hq hpq hs (ha i hi) (e i hi)
  constructor
  · calc
      _ = ∑ i ∈ range m, (arctan (u (i+1)/s)-arctan (u i/s)) :=
        sum_congr rfl (fun i hi => (H i (mem_range.mp hi)).1)
      _ = arctan (u m/s)-arctan (u 0/s) := sum_range_sub (fun i => arctan (u i/s)) m
      _ = _ := by rw [hu,hv,neg_div,arctan_neg,endpoint hp hs,endpoint hq hs]; ring
  · calc
      _ = ∑ i ∈ range m, (log (s^2+(u (i+1))^2)-log (s^2+(u i)^2)) :=
        sum_congr rfl (fun i hi => (H i (mem_range.mp hi)).2)
      _ = log (s^2+(u m)^2)-log (s^2+(u 0)^2) := sum_range_sub (fun i => log (s^2+(u i)^2)) m
      _ = _ := by rw [hu,hv,neg_sq,Real.log_div (by positivity) (by positivity)]

/-- Finite identity of Theorem 22 with m = n-1, for arbitrary compensation constants. -/
theorem compensated (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hu : u 0 = -p) (hv : u m = q)
    (ha : ∀ i < m, 0 < den p q (u i) (u (i+1)))
    (e : ∀ i < m, 2*p*q*(u (i+1)-u i) = s^2+q*(u i)^2+p*(u (i+1))^2)
    (C D : ℝ) :
    π*C/s = (m:ℝ) + (∑ i ∈ range m, excess p q s C D (u i) (u (i+1))) +
      C*((arctan (s/p)+arctan (s/q))/s) - D*log ((s^2+q^2)/(s^2+p^2)) := by
  obtain ⟨H,G⟩ := sums hp hq hpq hs hu hv ha e
  have U : (∑ i ∈ range m, angle p q s (u i) (u (i+1))/s) =
      (π-(arctan (s/p)+arctan (s/q)))/s := by
    rw [← H]
    simp only [div_eq_mul_inv, ← sum_mul]
  simp only [excess, sum_sub_distrib, sum_add_distrib, ← mul_sum, U, G,
      sum_const, card_range, nsmul_eq_mul]
  ring

#print axioms difference
#print axioms single
#print axioms endpoint
#print axioms sums
#print axioms compensated
end
end Periodic.PhaseAngle
