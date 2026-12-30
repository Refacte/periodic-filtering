import CriticalDenom
import CriticalHorner
namespace Periodic.CriticalInteger
noncomputable section
open Finset Periodic.CriticalDegree Periodic.CriticalPolynomial Periodic.CriticalDenom
open Periodic.CriticalTriangle
set_option maxHeartbeats 1400000
variable {i n m : ℕ}

def sourceInt (m n : ℕ) : ℤ :=
  (-1:ℤ)^(n+1)*((q m:ℤ)/(((n:ℤ)+1)*2^(n+1)))*n

def entry (z : ℤ) (n i : ℕ) : ℤ :=
  if (n+2)/2 ≤ i then (z/2^(n+1-i))*i.choose (n+1-i) else 0

/-- A row of the common-denominator coefficient recursion with signed
division. The omitted entries vanish by the binomial support. -/
def values (m n : ℕ) : ℤ :=
  if n = 0 then 0 else
    2*(sourceInt m n - ∑ i : Fin n, entry (values m i.val) n i.val) / n
termination_by n
decreasing_by exact i.isLt

theorem divide {a b : ℤ} {w : ℝ} (hb : 0 < b) (he : (a:ℝ)/b = w)
    (hw : ∃ z : ℤ, (z:ℝ) = w) : ((a/b:ℤ):ℝ) = w := by
  obtain ⟨z,rfl⟩ := hw
  have h : a = z*b := by
    exact_mod_cast (div_eq_iff (by positivity : (b:ℝ) ≠ 0)).mp he
  rw [h,Int.mul_ediv_cancel _ hb.ne']

theorem scale (h : n ≤ m) : ∃ z : ℤ, (z:ℝ) = q m * coeff n := by
  obtain ⟨z,hz⟩ := integral n
  obtain ⟨w,hw⟩ := nested h
  refine ⟨w*z,?_⟩
  rw [hw]
  push_cast
  rw [hz]
  ring

theorem unshift (hi : i < n) (hm : n ≤ m) :
    ∃ z : ℤ, (z:ℝ) = (q m * coeff i)/2^(n+1-i) := by
  obtain ⟨z,hz⟩ := integral i
  obtain ⟨w,hw⟩ := link hi hm
  refine ⟨z*n*w,?_⟩
  rw [hw]
  push_cast
  rw [hz]
  field_simp

theorem raw_source (hn : 1 ≤ n) (hm : n ≤ m) :
    (sourceInt m n:ℝ) = q m*source n := by
  have he : ∃ z : ℤ, (z:ℝ) = (q m:ℝ)/((n+1:ℝ)*2^(n+1)) := by
    obtain ⟨w,hw⟩ := CriticalDenom.forcing hn hm
    refine ⟨w,?_⟩
    rw [hw]
    push_cast
    field_simp
  have hd := divide (a := q m) (b := ((n:ℤ)+1)*2^(n+1)) (by positivity)
    (by push_cast; rfl) he
  unfold sourceInt source
  push_cast
  rw [hd]
  ring

theorem term_match {z : ℤ} (hi : i < n) (hm : n ≤ m)
    (hc : (z:ℝ) = q m*coeff i) :
    (entry z n i:ℝ) = q m*term coeff n i := by
  unfold entry term
  split
  · have hd := divide (a := z) (b := 2^(n+1-i)) (by positivity)
      (by push_cast; rw [hc]) (unshift hi hm)
    push_cast
    rw [hd,one_div,inv_pow]
    ring
  · rename_i h
    rw [Nat.choose_eq_zero_of_lt (by omega : i < n+1-i)]
    simp

theorem exact_rows (hm : n ≤ m) : (values m n:ℝ) = q m*coeff n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [values]
    by_cases hn : n = 0
    · subst n
      rw [if_pos rfl,(rows 0).zero]
      simp
    rw [if_neg hn]
    apply divide (by positivity) _ (scale hm)
    have hs : ∀ i : Fin n, (entry (values m i.val) n i.val:ℝ) = q m*term coeff n i.val :=
      fun i => term_match i.isLt hm (ih _ i.isLt (by omega))
    rw [(rows n).step n (by omega) le_rfl, ← Fin.sum_univ_eq_sum_range (fun i => term coeff n i) n]
    push_cast
    simp only [hs,raw_source (by omega : 1 ≤ n) hm,← mul_sum]
    ring

theorem paired (m P : ℕ) (x y : ℤ) :
    ((CriticalHorner.scan (values m) y P m (m+1) -
      CriticalHorner.scan (values m) x P m (m+1) : ℤ) : ℝ) / ((q m:ℝ)*2^(m*P)) =
    poly coeff m ((y:ℝ)/2^P) - poly coeff m ((x:ℝ)/2^P) := by
  have hp : (0:ℤ) < q m := by exact_mod_cast CriticalDenom.pos m
  have h := CriticalHorner.value (m := m) (p := coeff) (c := values m)
    hp (by intro i hi; push_cast; exact exact_rows hi) x y P
  push_cast at h ⊢
  exact h

#print axioms divide
#print axioms scale
#print axioms unshift
#print axioms raw_source
#print axioms term_match
#print axioms exact_rows
#print axioms paired
end
end Periodic.CriticalInteger
