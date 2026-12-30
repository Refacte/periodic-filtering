import AlternatingRoot
namespace Periodic.LagBox
noncomputable section
open AlternatingRoot Set
set_option maxHeartbeats 1600000

/-- By rational interval monotonicity, two alternating trials bound every face
of a tridiagonal system. Use dummy zero nodes for a finite problem. -/
theorem corners (L H : ℕ → ℝ) (F : ℝ → ℝ → ℝ) (G : ℕ → ℝ → ℝ → ℝ → ℝ)
    (hl : ∀ i, L i ≤ H i)
    (cf : ∀ v, Continuous fun t => F t v)
    (cg : ∀ i u v, Continuous fun t => G i u t v)
    (mf : ∀ t v w, v ≤ w → F t v ≤ F t w)
    (mg : ∀ i t u v a b, u ≤ a → v ≤ b → G i u t v ≤ G i a t b)
    (left : F (L 0) (H 1) ≤ 0 ∧ 0 ≤ F (H 0) (L 1))
    (rows : ∀ i, G i (H i) (L (i+1)) (H (i+2)) ≤ 0 ∧
      0 ≤ G i (L i) (H (i+1)) (L (i+2))) :
    ∃ x : ℕ → ℝ, (∀ i, x i ∈ Icc (L i) (H i)) ∧ ∀ i, eq F G x i (x i) = 0 := by
  apply solve L H F G hl
  · intro x i
    cases i with
    | zero => exact cf _
    | succ i => exact cg i _ _
  · intro x hx i
    cases i with
    | zero => exact ⟨(mf _ _ _ (hx 1).2).trans left.1,left.2.trans (mf _ _ _ (hx 1).1)⟩
    | succ i =>
      exact ⟨(mg i _ _ _ _ _ (hx i).2 (hx (i+2)).2).trans (rows i).1,
        (rows i).2.trans (mg i _ _ _ _ _ (hx i).1 (hx (i+2)).1)⟩
  · intro x y _ _ h i t _
    cases i with
    | zero => exact mf _ _ _ (h 1)
    | succ i => exact mg i _ _ _ _ _ (h i) (h (i+2))

theorem eliminated {l r M F : ℝ} :
    let y := (l+r-M)/2
    let u := F/2
    M+2*y-l-r = 0 ∧ F-2*u = 0 := by
  dsimp
  constructor <;> ring

theorem contact {z a b d : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (iso : 0 < d → a=0 ∧ b=0) (balance : z=2*d-a-b) : d = max z 0 / 2 := by
  rcases hd.eq_or_lt with h|h
  · rw [max_eq_right (by linarith : z ≤ 0)]
    linarith
  · obtain ⟨h₁,h₂⟩ := iso h
    rw [max_eq_left (by linarith : 0 ≤ z)]
    linarith

theorem certified {l u d D : ℝ} (hl : l ≤ d) (hu : d ≤ u) :
    (D < l → D < d) ∧ (u ≤ D → ¬ D < d) :=
  ⟨fun h => h.trans_le hl,fun h => not_lt.mpr (hu.trans h)⟩

#print axioms corners
#print axioms eliminated
#print axioms contact
#print axioms certified
end
end Periodic.LagBox
