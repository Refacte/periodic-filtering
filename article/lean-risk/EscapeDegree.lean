import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.Ring
namespace Periodic.EscapeDegree
open Finset fwdDiff
noncomputable section
set_option maxHeartbeats 900000

variable {R : Type*} [CommRing R] {f g : ℕ → R} {i j k : ℕ}

/-- Degree at most d in the sense of forward differences. -/
def Deg (f : ℕ → R) (d : ℕ) : Prop := Δ_[1]^[d+1] f = 0

theorem diff_zero (m : ℕ) : Δ_[1]^[m] (0 : ℕ → R) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    ext n
    simp [fwdDiff]

theorem tail (hf : Deg f i) (hk : i < k) : Δ_[1]^[k] f = 0 := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hk
  unfold Deg at hf
  rw [hm, add_comm, Function.iterate_add_apply, hf, diff_zero]

theorem raise (hf : Deg f i) (h : i ≤ j) : Deg f j := tail hf (by omega)

theorem constant (x : R) (i : ℕ) : Deg (fun _ => x) i := by
  unfold Deg
  rw [Function.iterate_succ_apply, fwdDiff_const]
  exact diff_zero i

theorem prev (hf : Deg f (i+1)) : Deg (Δ_[1] f) i := by
  unfold Deg at hf ⊢
  rw [Function.iterate_succ_apply] at hf
  exact hf

theorem next (hf : Deg (Δ_[1] f) i) : Deg f (i+1) := by
  unfold Deg at hf ⊢
  rw [Function.iterate_succ_apply]
  exact hf

theorem shift (hf : Deg f i) : Deg (fun t => f (t+1)) i := by
  unfold Deg at hf ⊢
  ext t
  rw [fwdDiff_iter_comp_add, hf]
  rfl

theorem add (hf : Deg f i) (hg : Deg g i) : Deg (f+g) i := by
  have aux (m : ℕ) : Δ_[1]^[m] (f+g) = Δ_[1]^[m] f + Δ_[1]^[m] g := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        Function.iterate_succ_apply', ih, fwdDiff_add]
  unfold Deg at hf hg ⊢
  rw [aux, hf, hg, add_zero]

theorem sum {α : Type*} (s : Finset α) (a : α → ℕ → R)
    (ha : ∀ r ∈ s, Deg (a r) i) : Deg (fun t => ∑ r ∈ s, a r t) i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant (0 : R) i
  | @insert b s hb ih =>
    simp only [sum_insert hb]
    exact add (ha b (mem_insert_self _ _)) (ih fun r hr => ha r (mem_insert_of_mem hr))

theorem delta_product (f g : ℕ → R) :
    Δ_[1] (f*g) = Δ_[1] f * g + (fun t => f (t+1)) * Δ_[1] g := by
  ext t
  simp only [fwdDiff, Pi.add_apply, Pi.mul_apply]
  ring

theorem product (hf : Deg f i) (hg : Deg g j) : Deg (f*g) (i+j) := by
  generalize h : i+j = k
  induction k generalizing i j f g with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i j
    change Δ_[1] f = 0 at hf
    change Δ_[1] g = 0 at hg
    change Δ_[1] (f*g) = 0
    rw [delta_product, hf, hg, mul_zero, zero_mul, add_zero]
  | succ k ih =>
    apply next
    rw [delta_product]
    apply add
    · cases i with
      | zero =>
        change Δ_[1] f = 0 at hf
        rw [hf, zero_mul]
        exact diff_zero (k+1)
      | succ i => exact ih (prev hf) hg (by omega)
    · cases j with
      | zero =>
        change Δ_[1] g = 0 at hg
        rw [hg, mul_zero]
        exact diff_zero (k+1)
      | succ j => exact ih (shift hf) (prev hg) (by omega)

theorem scale (hf : Deg f i) (x : R) : Deg (fun t => f t * x) i :=
  product hf (constant x 0)

#print axioms diff_zero
#print axioms tail
#print axioms raise
#print axioms constant
#print axioms prev
#print axioms next
#print axioms shift
#print axioms add
#print axioms sum
#print axioms delta_product
#print axioms product
#print axioms scale
end
end Periodic.EscapeDegree

