import LogScale

namespace Periodic.RoundMatrix
noncomputable section
set_option maxHeartbeats 1800000

variable {n : ℕ}

def form (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :=
  ∑ i, ∑ j, A i j * x i * x j

def down (h : ℝ) (A : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  h * ⌊A i j / h⌋

def adjusted (h : ℝ) (A : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  down h A i j + if i = j then n*h else 0

theorem grid {h a : ℝ} (hh : 0 < h) :
    |h * ⌊a / h⌋ - a| ≤ h := by
  have up := (le_div_iff₀ hh).mp (Int.floor_le (a / h))
  have lo := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (a / h))
  rw [abs_le]
  constructor <;> nlinarith

theorem term {e h : ℝ} (eh : |e| ≤ h) (x y : ℝ) :
    |e*x*y| ≤ h/2*(x^2+y^2) := by
  have h0 := (abs_nonneg e).trans eh
  rw [abs_mul, abs_mul]
  have k : |x| * |y| ≤ (x^2+y^2)/2 := by
    nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  calc
    _ = |e| * (|x| * |y|) := by ring
    _ ≤ h*((x^2+y^2)/2) := mul_le_mul eh k (by positivity) h0
    _ = _ := by ring

theorem deviation (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    {h : ℝ} (hh : 0 < h) :
    |form (down h A) x - form A x| ≤ n*h*(∑ i, x i^2) := by
  unfold form
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _)
    (le_trans (b := ∑ i, ∑ j, h/2*(x i^2+x j^2)) ?_ ?_)
  · apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro j _
    rw [← sub_mul, ← sub_mul]
    exact term (grid hh) _ _
  · simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem diagonal (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (h : ℝ) :
    form (adjusted h A) x = form (down h A) x + n*h*(∑ i, x i^2) := by
  simp [form, adjusted, add_mul, Finset.sum_add_distrib, ite_mul,
    ← Finset.mul_sum, mul_assoc, sq]

theorem sandwich (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    {h : ℝ} (hh : 0 < h) :
    form A x ≤ form (adjusted h A) x ∧
    form (adjusted h A) x ≤ form A x + 2*n*h*(∑ i, x i^2) := by
  have k := abs_le.mp (deviation A x hh)
  rw [diagonal]
  constructor <;> linarith

theorem relative (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    {h : ℝ} (hh : 0 < h) (hn : 0 < n)
    (least : 16*n^3*h*(∑ i, x i^2) ≤ form A x) :
    form A x ≤ form (adjusted h A) x ∧
    form (adjusted h A) x ≤ (1+1/(8*(n:ℝ)^2))*form A x := by
  obtain ⟨lo,hi⟩ := sandwich A x hh
  refine ⟨lo, hi.trans ?_⟩
  have nd : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  linarith

#print axioms grid
#print axioms term
#print axioms deviation
#print axioms diagonal
#print axioms sandwich
#print axioms relative
end
end Periodic.RoundMatrix
