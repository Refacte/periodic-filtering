import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace Filter122.Eliminate
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

-- A forward index numbers consecutive rows from the terminal toward the fold.
theorem affine (C H : ℕ → E →ₗ[K] E) (b p r : ℕ → E) (m : ℕ)
    (hb : ∀ i < m, C i (b (i+1)) + H i (b i) = r i)
    (hp : ∀ i < m, C i (p (i+1)) + H i (p i) = 0)
    (y : K) (i : ℕ) (hi : i < m) :
    C i (b (i+1) + y • p (i+1)) + H i (b i + y • p i) = r i := by
  rw [map_add, map_smul, map_add, map_smul, add_add_add_comm, hb i hi, ← smul_add,
      hp i hi, smul_zero, add_zero]

theorem unique (C H : ℕ → E →ₗ[K] E) (b p r x : ℕ → E) (m : ℕ)
    (hc : ∀ i < m, Function.Injective (C i))
    (hb : ∀ i < m, C i (b (i+1)) + H i (b i) = r i)
    (hp : ∀ i < m, C i (p (i+1)) + H i (p i) = 0)
    (y : K) (ht : x 0 = b 0 + y • p 0)
    (hx : ∀ i < m, C i (x (i+1)) + H i (x i) = r i) :
    ∀ i ≤ m, x i = b i + y • p i := by
  intro i hi
  induction i with
  | zero => exact ht
  | succ i ih =>
    have h := hx i hi
    rw [ih (Nat.le_of_lt hi)] at h
    exact hc i hi (add_right_cancel (h.trans (affine C H b p r m hb hp y i hi).symm))

theorem reduced (G F : E →ₗ[K] K) (b p : E) (y t g h u v r s : K) :
    (g*G (b+y • p)-F (b+y • p)+u*t = r ∧ h*G (b+y • p)+v*t = s) ↔
    ((g*G p-F p)*y+u*t = r-g*G b+F b ∧ h*G p*y+v*t = s-h*G b) := by
  simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring
  · rintro ⟨h1,h2⟩
    constructor
    · calc
        _ = (g*G p-F p)*y+u*t + g*G b-F b := by ring
        _ = _ := by rw [h1]; ring
    · calc
        _ = h*G p*y+v*t + h*G b := by ring
        _ = _ := by rw [h2]; ring

#print axioms affine
#print axioms unique
#print axioms reduced
end Filter122.Eliminate
