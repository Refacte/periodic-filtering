import FaceEnergy
namespace Periodic.FaceUnique
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

theorem middle (f : feasible p l r C x) (g : feasible p l r C y) :
    feasible p l r C (avg x y) := by
  intro i a b c
  have hl := f i a b c
  have hr := g i a b c
  unfold tapAt Moments.weights avg at *
  linarith only [hl,hr]

theorem strictCell (hp : KernelLimit.Regular p) (k : KKT p l r C x d)
    (f : feasible p l r C y) (a : x l = y l) (b : x r = y r) (e : l < r)
    (w : total p l (r-l) y ≤ total p l (r-l) x)
    {i : ℕ} (hi : i < r-l) :
    (loss p x (l+i) + loss p y (l+i))/2 ≤ loss p (avg x y) (l+i) := by
  have eq := FaceEnergy.minimum hp k (middle k.feas f)
    (by simp [avg,← a]) (by simp [avg,← b]) e
  by_contra! bad
  have h := Finset.sum_lt_sum (s := Finset.range (r-l))
    (f := fun j => loss p (avg x y) (l+j))
    (g := fun j => (loss p x (l+j)+loss p y (l+j))/2)
    (fun j _ => cell_le hp _ _ _) ⟨i,Finset.mem_range.mpr hi,bad⟩
  rw [← Finset.sum_div, Finset.sum_add_distrib] at h
  unfold total at eq w
  linarith only [eq,w,h]

theorem fixed (hp : KernelLimit.Regular p) (g : UniPoint.Limit p x z)
    (k : KKT p l r C x d)
    (f : feasible p l r C y) (a : x l = y l) (b : x r = y r) (e : l < r)
    (w : total p l (r-l) y ≤ total p l (r-l) x) :
    ∀ i, l ≤ i → i ≤ r → x i = y i := by
  have j (t : ℕ) (ht : l+t ≤ r) : x (l+t) = y (l+t) := by
    induction t with
    | zero => exact a
    | succ t ih =>
      have s := strictCell hp k f a b e w (i:=t) (by omega)
      exact UniCell.step hp g (l+t) (ih (by omega)) (triangle hp _ _ _ s)
  intro i hl hr
  simpa only [Nat.add_sub_of_le hl] using j (i-l) (by omega)

theorem compare (hp : KernelLimit.Regular p) (g : UniPoint.Limit p x z)
    (k : KKT p l r C x d) {u : Path} (q : KKT p l r C y u)
    (a : x l = y l) (b : x r = y r) (e : l < r) :
    ∀ i, l ≤ i → i ≤ r → x i = y i :=
  fixed hp g k q.feas a b e (FaceEnergy.minimum hp q k.feas a.symm b.symm e)

#print axioms middle
#print axioms strictCell
#print axioms fixed
#print axioms compare
end
end Periodic.FaceUnique
