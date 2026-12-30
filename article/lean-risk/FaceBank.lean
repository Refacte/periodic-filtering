import FacePhysical
import FaceWindow
namespace Periodic.FaceBank
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

open FaceFill FaceWindow FacePhysical
variable {I : Finset ℕ} {L H : Path} {c : ℕ → Bool}

theorem unique (a : UniPoint.Limit p x z) (b : UniPoint.Limit p x d) : z = d := by
  ext i
  by_cases e : i=0
  · rw [e,a.start,b.start]
  have aux (u : Path) (h : UniPoint.Limit p x u) :
      -u i = max (FaceCell.row p x i) 0 / 2 := by
    have bal := h.bal i (by omega)
    unfold FaceCell.row
    rcases (h.upper i).eq_or_lt with v|v
    · rw [max_eq_right (by linarith only [bal,v,h.upper (i-1),h.upper (i+1)])]
      linarith
    obtain ⟨_,u₁,u₂⟩ := h.iso i v
    rw [max_eq_left (by linarith only [bal,u₁,u₂,v])]
    linarith
  exact neg_injective ((aux z a).trans (aux d b).symm)

theorem fromOpt (hp : KernelLimit.Regular p)
    (hx : Infimum.full x)
    (hJ : Objective.J p x (1/16) = Objective.optimum p Infimum.full (1/16))
    (g : UniPoint.Limit p x z)
    (e : z l = 0 ∧ z r = 0)
    (cover : ∀ i, l < i → i < r → z i < 0 → i ∈ C) :
    TrueWindow p l r C x z := by
  obtain ⟨v,w,f,h,u,s⟩ := plateau hp
  have a := UniCell.unique hp (by norm_num : (0:ℝ) ≤ 1/16) g hx f hJ h
  subst v
  have b := unique g u
  subst w
  refine ⟨g,e,fun i _ _ _ => (s i).1,?_⟩
  intro i hi hr hn
  exact ⟨cover i hi hr hn,(mul_eq_zero.mp (s i).2).resolve_right hn.ne⟩

theorem certify (hp : KernelLimit.Regular p)
    (hx : Infimum.full x)
    (hJ : Objective.J p x (1/16) = Objective.optimum p Infimum.full (1/16))
    (g : UniPoint.Limit p x z)
    (e : z l = 0 ∧ z r = 0)
    (cover : ∀ i, l < i → i < r → z i < 0 → i ∈ C)
    (q : FaceBounds.Box p l r C I (fill p I L) (fill p I H))
    (s : Alternating p l r I L H c) (a : x l ∈ Icc (L l) (H l))
    (b : x r ∈ Icc (L r) (H r)) {i : ℕ} (hl : l < i) (hr : i < r) :
    (z i < 0 ↔ i ∈ I) ∧
    (i ∈ I → FaceCell.row p (fill p I L) i / 2 ≤ -z i ∧
      -z i ≤ FaceCell.row p (fill p I H) i / 2) ∧
    (i ∉ I → z i = 0) :=
  four hp (fromOpt hp hx hJ g e cover) q s a b hl hr

#print axioms unique
#print axioms fromOpt
#print axioms certify
end
end Periodic.FaceBank
