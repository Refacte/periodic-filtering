import FaceRestore
namespace Periodic.FaceFree
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

def slope (p : ℝ → ℝ) (x d : Path) (l : ℕ) := A (cells p) x l + d (l+1)

theorem partialSum (hp : KernelLimit.Regular p) (k : KKT p l r C x d)
    (f : feasible p l r C y) (n : ℕ) (b : 0 < n) (u : l+n ≤ r) :
    flux p x d y (l+n) + (y l-x l)*slope p x d l ≤ total p l n y - total p l n x := by
  induction n with
  | zero => omega
  | succ t ih =>
    by_cases e : t=0
    · subst t
      simp [flux,total,k.ends.1,slope]
      linarith only [tangent hp x y l]
    have s := increment hp k f (i:=l+t) (by omega) (by omega)
    have v := ih (by omega) (by omega)
    unfold total at v ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    rw [← Nat.add_assoc]
    linarith only [v,s]

theorem support (hp : KernelLimit.Regular p) (k : KKT p l r C x d)
    (f : feasible p l r C y) (b : x r = y r) (e : l < r) :
    (y l-x l)*slope p x d l ≤ total p l (r-l) y - total p l (r-l) x := by
  have q := partialSum hp k f (r-l) (by omega) (by omega)
  rw [Nat.add_sub_of_le e.le] at q
  simpa [flux,k.ends.2,← b] using q

theorem quadratic (hp : KernelLimit.Regular p) (k : KKT p l r C x d)
    (f : feasible p l r C y) (b : x r = y r) (e : l < r) {a s : ℝ}
    (hs : 0 ≤ s) (ht : slope p x d l + a + s*x l = 0) :
    total p l (r-l) x + a*x l + s*(x l)^2/2 + s*(y l-x l)^2/2 ≤
      total p l (r-l) y + a*y l + s*(y l)^2/2 := by
  have u := congrArg (fun t : ℝ => (y l-x l)*t) ht
  have w := mul_nonneg hs (sq_nonneg (y l-x l))
  linarith only [u,support hp k f b e,w]

#print axioms partialSum
#print axioms support
#print axioms quadratic
end
end Periodic.FaceFree
