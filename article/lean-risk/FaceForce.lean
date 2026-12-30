import FaceFree
import FaceWindow
namespace Periodic.FaceForce
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

open FaceFill FaceWindow FaceColor FaceFree
variable {I : Finset ℕ} {L H : Path} {c : ℕ → Bool} {a s : ℝ}

def first (p : ℝ → ℝ) (l : ℕ) (I : Finset ℕ) (a s : ℝ) (v : Path) :=
  slope p (fill p I v) (depth p I (fill p I v)) l + a + s * fill p I v l

def field (p : ℝ → ℝ) (l r : ℕ) (I : Finset ℕ) (a s : ℝ) (x : Path) (i : ℕ) :=
  if i = l then first p l I a s else FaceWindow.field p l r I x i

theorem cts (hp : KernelLimit.Regular p) (i : ℕ) :
    Continuous (field p l r I a s x i) := by
  unfold field
  split
  · have j : Continuous (fun v => A (cells p) v l) := by
      apply continuous_iff_seqContinuous.mpr
      intro t y e
      exact UniBalance.pass hp e l (continuous_const.sub continuous_id')
    have m : Continuous (fun v => depth p I v (l+1)) := by
      by_cases h : l+1 ∈ I
      · simp only [depth,if_pos h]
        exact (FaceOrder.cts hp _).div_const _
      simp only [depth,if_neg h]
      exact continuous_const
    have f := FaceFill.cts p I
    exact (((j.add m).comp f).add continuous_const).add
      (continuous_const.mul ((continuous_apply l).comp f))
  exact FaceWindow.cts hp i

theorem mono (hp : KernelLimit.Regular p)
    (q : FaceBounds.Box p l r C I (fill p I L) (fill p I H))
    (h : Alternating p l r I L H c) (k : colored I c l) :
    colorMono c (field p l r I a s x) := by
  intro i v w e d
  by_cases f : i = l
  · subst i
    have t : l ∉ I := fun u => lt_irrefl _ (q.loc _ u).1
    have u := FaceMirror.right (p:=p) hp t
      (fun j b => ⟨Nat.zero_lt_of_lt (q.loc _ b).1,q.sep j b⟩) k e d
    have g : fill p I v l = fill p I w l := by rw [free t,free t,e]
    have m : A (cells p) (fill p I v) l ≤ A (cells p) (fill p I w) l :=
      FaceOrder.mono_cell hp _ g.le u.1 (show Continuous (fun t : ℝ => 1-t) by fun_prop)
        (fun t ht => sub_nonneg.mpr ht.2)
    simp only [field,ite_true,first,FaceFree.slope,g]
    exact add_le_add (add_le_add (add_le_add m u.2) le_rfl) le_rfl
  rw [field,if_neg f]
  exact FaceWindow.order hp q h i _ _ e d

theorem test (h : Alternating p l r I L H c)
    (b : x r ∈ Icc (L r) (H r)) {lo hi : ℝ}
    (a₀ : lo ≤ a) (a₁ : a ≤ hi)
    (u : first p l I hi s (corner c L H (c l)) ≤ 0)
    (v : 0 ≤ first p l I lo s (corner c H L (c l))) :
    tests c L H (field p l r I a s x) := by
  intro i
  by_cases k : i = l
  · subst i
    simp only [field,ite_true,first] at *
    constructor <;> linarith only [a₀,a₁,u,v]
  rw [field,if_neg k]
  by_cases j : i = r
  · subst i
    simp only [FaceWindow.field,or_true,ite_true,corner]
    exact ⟨sub_nonpos.mpr b.1,sub_nonneg.mpr b.2⟩
  simp only [FaceWindow.field,if_neg (by tauto : ¬ (i = l ∨ i = r))]
  by_cases t : l < i ∧ i < r ∧ i ∉ I
  · simp only [if_pos t]
    exact h.signs i t.1 t.2.1 t.2.2
  simp [t]

#print axioms cts
#print axioms mono
#print axioms test
end
end Periodic.FaceForce
