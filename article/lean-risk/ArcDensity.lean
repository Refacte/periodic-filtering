import ArcRatio

namespace Periodic.ArcDensity
noncomputable section
set_option maxHeartbeats 2200000

/-- Samples of p(s+j)/p(s), with successive drops bounded by the first
one. This follows already from nonnegative discrete second differences. -/
structure Shape (q : ℕ → ℝ) (ℓ : ℝ) : Prop where
  norm : q 0 = 1
  positive : ∀ j, 0 < q j
  falling : ∀ j, q (j+1) ≤ q j
  convex : ∀ j, q (j+1)-q (j+2) ≤ q j-q (j+1)
  drop : q 0-q 1=ℓ
  small : ℓ ≤ 0.05

variable {q : ℕ → ℝ} {ℓ : ℝ} {j : ℕ}

def loss (q : ℕ → ℝ) (j : ℕ) := (q j-q (j+1))/q j

theorem dropBound (h : Shape q ℓ) (j : ℕ) : q j-q (j+1) ≤ ℓ := by
  induction j with
  | zero => exact h.drop.le
  | succ i ih => exact (h.convex i).trans ih

theorem nonnegative (h : Shape q ℓ) : 0 ≤ ℓ :=
  (sub_nonneg.mpr (h.falling 0)).trans h.drop.le

theorem secant (h : Shape q ℓ) (j : ℕ) : 1-(j:ℝ)*ℓ ≤ q j := by
  induction j with
  | zero => simp [h.norm]
  | succ i ih =>
    push_cast
    linarith only [ih,dropBound h i]

theorem persist (h : Shape q ℓ) (hj : (j:ℝ)*ℓ ≤ 0.35) : 0.82*q j < q (j+2) := by
  linarith only [dropBound h j,dropBound h (j+1),secant h j,hj,h.small]

theorem lossBound (h : Shape q ℓ) (hj : (j:ℝ)*ℓ ≤ 0.30) :
    0 ≤ loss q j ∧ loss q j ≤ 0.072 := by
  refine ⟨div_nonneg (sub_nonneg.mpr (h.falling j)) (h.positive j).le,?_⟩
  apply (div_le_iff₀ (h.positive j)).mpr
  linarith only [dropBound h j,secant h j,hj,h.small]

theorem tight (h : Shape q ℓ) (hj : (j:ℝ)*ℓ ≤ 0.20) :
    loss q j ≤ 1.25*ℓ := by
  apply (div_le_iff₀ (h.positive j)).mpr
  have u : 0.8 ≤ q j := by linarith only [secant h j,hj]
  linarith only [dropBound h j,mul_le_mul_of_nonneg_left u (nonnegative h)]

theorem zero (h : Shape q ℓ) : loss q 0 = ℓ := by
  unfold loss
  rw [h.drop,h.norm,div_one]

theorem successor {K : ℝ} (h : Shape q ℓ) (hj : (j:ℝ)*ℓ ≤ K) :
    ((j+1:ℕ):ℝ)*ℓ ≤ K+0.05 := by
  push_cast
  linarith only [hj,h.small]

#print axioms dropBound
#print axioms nonnegative
#print axioms secant
#print axioms persist
#print axioms lossBound
#print axioms tight
#print axioms zero
#print axioms successor
end
end Periodic.ArcDensity
