import FaceFree
import FaceBack
import FaceUnique
namespace Periodic.FaceEqual
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

open FaceFree
variable {u : Path} {a s : ℝ}

theorem equalCell (hp : KernelLimit.Regular p) (k : KKT p l r C x d)
    (q : KKT p l r C y u) (b : x r = y r) (e : l < r)
    (hs : 0 ≤ s) (hx : slope p x d l + a + s*x l = 0)
    (hy : slope p y u l + a + s*y l = 0)
    {i : ℕ} (hi : i < r-l) :
    (loss p x (l+i) + loss p y (l+i))/2 ≤ loss p (avg x y) (l+i) := by
  have f := FaceUnique.middle k.feas q.feas
  have j := FaceFree.support hp k f (by simp [avg,← b]) e
  have w := FaceFree.support hp q f (by simp [avg,b]) e
  have eq : total p l (r-l) x + total p l (r-l) y ≤ 2*total p l (r-l) (avg x y) := by
    have h₁ := congrArg (fun t : ℝ => (y l-x l)*t) hx
    have h₂ := congrArg (fun t : ℝ => (x l-y l)*t) hy
    have v : avg x y l = (x l + y l)/2 := rfl
    rw [v] at j w
    linarith only [j,w,h₁,h₂,mul_nonneg hs (sq_nonneg (x l-y l))]
  by_contra! bad
  have h := Finset.sum_lt_sum (s := Finset.range (r-l))
    (f := fun j => loss p (avg x y) (l+j))
    (g := fun j => (loss p x (l+j)+loss p y (l+j))/2)
    (fun j _ => cell_le hp _ _ _) ⟨i,Finset.mem_range.mpr hi,bad⟩
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  unfold total at eq
  linarith only [eq,h]


theorem same (hp : KernelLimit.Regular p) (g : UniPoint.Limit p x z)
    (k : KKT p l r C x d) (q : KKT p l r C y u) (b : x r = y r) (e : l < r)
    (hs : 0 ≤ s) (hx : slope p x d l + a + s*x l = 0)
    (hy : slope p y u l + a + s*y l = 0) :
    ∀ i, l ≤ i → i ≤ r → x i = y i := by
  intro i hl hr
  induction hr using Nat.decreasingInduction with
  | self => exact b
  | of_succ i hi ih =>
    have h := equalCell hp k q b e hs hx hy (i:=i-l) (by omega)
    rw [Nat.add_sub_of_le hl] at h
    exact FaceBack.step hp g i (ih (by omega)) (UniCell.triangle hp _ _ _ h)

#print axioms equalCell
#print axioms same
end
end Periodic.FaceEqual
