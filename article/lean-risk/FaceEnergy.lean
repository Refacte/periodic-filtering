import FaceCell
namespace Periodic.FaceEnergy
noncomputable section
open Grid Physical Frame UniCell Set FaceCell 
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

def total (p : ℝ → ℝ) (l n : ℕ) (x : Path) :=
  ∑ i ∈ Finset.range n, loss p x (l+i)

def feasible (p : ℝ → ℝ) (l r : ℕ) (C : Set ℕ) (x : Path) :=
  ∀ i, l < i → i < r → i ∈ C → 0 ≤ tapAt p x i

structure KKT (p : ℝ → ℝ) (l r : ℕ) (C : Set ℕ) (x d : Path) : Prop where
  ends : d l = 0 ∧ d r = 0
  feas : feasible p l r C x
  slack : ∀ i, l < i → i < r → d i = 0 ∨ (i ∈ C ∧ 0 < d i ∧ tapAt p x i = 0)
  stat : ∀ i, l < i → i < r → FaceCell.row p x i = 2*d i - d (i-1) - d (i+1)

def flux (p : ℝ → ℝ) (x d y : Path) (i : ℕ) :=
  (y i-x i)*(B (cells p) x (i-1) + d (i-1)) - (y (i-1) - x (i-1))*d i

theorem increment (hp : KernelLimit.Regular p) (k : KKT p l r C x d)
    (f : feasible p l r C y) {i : ℕ} (hl : l < i) (hr : i < r) :
    flux p x d y (i+1) ≤ flux p x d y i + (loss p y i - loss p x i) := by
  have h : 0 ≤ d i * (tapAt p y i - tapAt p x i) := by
    rcases k.slack i hl hr with t | ⟨a,b,c⟩
    · rw [t,zero_mul]
    · rw [c,sub_zero]
      exact mul_nonneg b.le (f i hl hr a)
  have e := k.stat i hl hr
  unfold FaceCell.row at e
  have u := congrArg (fun b : ℝ => (y i-x i)*b) e
  unfold tapAt Moments.weights at h
  unfold flux
  simp only [Nat.add_sub_cancel]
  linarith only [u,h,tangent hp x y i]

theorem partialSum (hp : KernelLimit.Regular p) (k : KKT p l r C x d)
    (f : feasible p l r C y) (a : x l = y l) (n : ℕ) (b : 0 < n) (u : l+n ≤ r) :
    flux p x d y (l+n) ≤ total p l n y - total p l n x := by
  induction n with
  | zero => omega
  | succ t ih =>
    by_cases e : t=0
    · subst t
      simpa [flux,total,k.ends.1,← a] using tangent hp x y l
    have s := increment hp k f (i:=l+t) (by omega) (by omega)
    have v := ih (by omega) (by omega)
    unfold total at v ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    rw [← Nat.add_assoc]
    linarith only [v,s]

theorem minimum (hp : KernelLimit.Regular p) (k : KKT p l r C x d)
    (f : feasible p l r C y) (a : x l = y l) (b : x r = y r) (e : l < r) :
    total p l (r-l) x ≤ total p l (r-l) y := by
  have q := partialSum hp k f a (r-l) (by omega) (by omega)
  rw [Nat.add_sub_of_le e.le] at q
  simp only [flux,k.ends.2,← b,sub_self,zero_mul,mul_zero] at q
  exact sub_nonneg.mp q

#print axioms increment
#print axioms partialSum
#print axioms minimum
end
end Periodic.FaceEnergy
