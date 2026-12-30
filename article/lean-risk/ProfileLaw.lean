import ProfileExact
namespace Periodic.ProfileLaw
noncomputable section
open ProfileCell ProfileExact ProfileFormula ProfileD ProfileUnique Set
set_option maxHeartbeats 2800000

variable {r : ℝ} {x : ℕ → ℝ}
def T (x : ℕ → ℝ) (n : ℕ) := t₀ (x n) (x (n+1))
def E (x : ℕ → ℝ) (n : ℕ) := 1-t₁ (x n) (x (n+1))

theorem ordinates (h : Solution r x) :
    ∀ n, x n ∈ Ioo (0:ℝ) (1/4) ∧
         x n ∈ Icc (v (ProfileList.L n)) (v (ProfileList.H n)) := by
  obtain ⟨t,y,hy,ht,hb,hs⟩ := ProfileFaces.existence faces
  obtain ⟨_,ex⟩ := ProfileUnique.unique hy h hs
  rw [← ex]
  intro n
  refine ⟨hs _,?_⟩
  cases n with
  | succ n => exact hb n
  | zero =>
    rw [hy.first]
    constructor
    · refine ProfileStart.ledge.trans ?_
      rcases (show ProfileStart.u ≤ t from ht.1).eq_or_lt with g|g
      · rw [g]
      · exact (start_mono (by norm_num [ProfileStart.u]) g).le
    · refine le_trans ?_ ProfileStart.hedge
      rcases (show t ≤ ProfileStart.w from ht.2).eq_or_lt with g|g
      · rw [g]
      · exact (start_mono hy.range.1.le g).le

theorem cell (h : Solution r x) (n : ℕ) :
    x n = T x n*(1-E x n) ∧ x (n+1) = E x n*(1-T x n) ∧
    a (x n) (x (n+1)) = 1/2-(1-T x n)^2+(E x n)^2 ∧
    b (x n) (x (n+1)) = -1/2+(T x n)^2+2*E x n-(E x n)^2 := by
  have hx := (ordinates h n).1
  have hy := (ordinates h (n+1)).1
  obtain ⟨ha,hb⟩ := explicit hx hy
  have he := (roots hx hy).2.2.2
  have h₁ := he 0
  have h₂ := he 1
  rw [formula] at h₁ h₂
  unfold T E
  rw [ha,hb]
  refine ⟨by linarith only [h₁],by linarith only [h₂],?_,?_⟩ <;>
    unfold t₀ t₁ <;> ring

theorem initial (h : Solution r x) :
    T x 0*(1-E x 0) = (1+r)*root r ∧
    (1-T x 0)^2 = 2*root r-(root r)^2+r^2+(E x 0)^2 := by
  have e := h.initial
  unfold boundary at e
  exact ⟨(cell h 0).1.symm.trans h.first,by linarith only [(cell h 0).2.2.1,e]⟩

theorem flat (h : Solution r x) (n : ℕ) :
    (1-T x (n+1))^2=(T x n)^2+2*E x n-(E x n)^2+(E x (n+1))^2 ∧
    T x (n+1)*(1-E x (n+1)) = E x n*(1-T x n) := by
  exact ⟨by linarith only [h.tail n,(cell h n).2.2.2,(cell h (n+1)).2.2.1],
    (cell h (n+1)).1.symm.trans (cell h n).2.1⟩

#print axioms ordinates
#print axioms cell
#print axioms initial
#print axioms flat
end
end Periodic.ProfileLaw
