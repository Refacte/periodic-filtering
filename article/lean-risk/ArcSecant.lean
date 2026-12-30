import ArcAssembly
import ArcCubic
import Shape
import Mathlib.Analysis.Convex.Function

namespace Periodic.ArcSecant
noncomputable section
open Set ArcDensity ArcContact ArcWindow Frame Physical
set_option maxHeartbeats 2600000

variable {p : ℝ → ℝ} {x t e z T E : ℕ → ℝ} {ℓ : ℝ}

def knots (p : ℝ → ℝ) (i : ℕ) := p i

theorem before (c : ConvexOn ℝ (Ici 0) p) (j : ℕ)
    (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    cells p j u ≤ knots p j+(knots p (j+1)-knots p j)*u := by
  have g := c.2 (show (j:ℝ) ∈ Ici 0 from mem_Ici.mpr (Nat.cast_nonneg _))
    (show ((j+1:ℕ):ℝ) ∈ Ici 0 from mem_Ici.mpr (Nat.cast_nonneg _))
    (sub_nonneg.mpr hu.2.le) hu.1.le (sub_add_cancel 1 u)
  simp only [smul_eq_mul] at g
  rw [show (1-u)*(j:ℝ)+u*((j+1:ℕ):ℝ)=(j:ℝ)+u by push_cast;ring] at g
  unfold cells knots
  linarith only [g]

theorem after (c : ConvexOn ℝ (Ici 0) p) (j : ℕ)
    (u : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    knots p (j+1)+(knots p (j+1)-knots p j)*u ≤ cells p (j+1) u := by
  have hp : 0 < 1+u := by linarith only [hu.1]
  have g := c.2 (show (j:ℝ) ∈ Ici 0 from mem_Ici.mpr (Nat.cast_nonneg _))
    (show ((j+1:ℕ):ℝ)+u ∈ Ici 0 from mem_Ici.mpr (add_nonneg (Nat.cast_nonneg _) hu.1.le))
    (div_nonneg hu.1.le hp.le) (div_nonneg zero_le_one hp.le)
    (show u/(1+u)+1/(1+u)=1 by field_simp;ring)
  simp only [smul_eq_mul] at g
  rw [show u/(1+u)*(j:ℝ)+1/(1+u)*(((j+1:ℕ):ℝ)+u)=((j+1:ℕ):ℝ) by
    push_cast;field_simp;ring] at g
  field_simp at g
  unfold cells knots
  linarith only [g]

def K (p : ℝ → ℝ) (x : ℕ → ℝ) (j : ℕ) :=
  kernel (cells p j) (x j/2) (x (j+1)/2)

def Roots (p : ℝ → ℝ) (x t e : ℕ → ℝ) : Prop :=
  ∀ j, 0 < x j → 0 < x (j+1) →
    t j < 1-e j ∧ K p x j (t j) = 0 ∧ K p x j (1-e j) = 0

theorem comparisons (hp : Continuous p) (c : ConvexOn ℝ (Ici 0) p)
    (w : Contact (knots p) x z t e) (roots : Roots p x t e) :
    Secants (knots p) x t e := by
  intro j h₁ h₂ h₃
  obtain ⟨hl,al,bl⟩ := roots j h₁ h₂
  obtain ⟨hr,ar,br⟩ := roots (j+1) h₂ h₃
  have cont (i : ℕ) : Continuous (cells p i) := by unfold cells;fun_prop
  have u := ArcCubic.right (ShapeCore.cell (cont j) (x j/2) (x (j+1)/2))
    (before c j) (w.left j).1 (sub_le_self _ (w.right j).1) hl al bl
  have v := ArcCubic.left (ShapeCore.cell (cont (j+1)) (x (j+1)/2) (x (j+2)/2))
    (after c j) (w.left (j+1)).1 (sub_le_self _ (w.right (j+1)).1) hr ar br
  rw [(values _ _ _).2] at u
  rw [(values _ _ _).1] at v
  have h : loss (knots p) j*knots p j = knots p j-knots p (j+1) :=
    div_mul_cancel₀ _ (w.pos j).ne'
  apply (mul_le_mul_iff_right₀ (w.pos j)).mp
  linarith only [u,v,congrArg (fun r => r*(t (j+1)*(1-e (j+1))*(4+t (j+1)-e (j+1))
    -e j*(1-t j)*(2+t j-e j))) h]

theorem shape (hn : p 0=1) (hp : ∀ u ∈ Ici (0:ℝ), 0 < p u) (hm : AntitoneOn p (Ici 0))
    (c : ConvexOn ℝ (Ici 0) p) (hd : 1-p 1=ℓ) (hl : ℓ ≤ 0.05) :
    Shape (knots p) ℓ := by
  refine ⟨by simpa [knots] using hn,fun j => hp j (mem_Ici.mpr (Nat.cast_nonneg _)),?_,?_,by simpa [knots,hn] using hd,hl⟩
  · intro j
    exact hm (mem_Ici.mpr (Nat.cast_nonneg j)) (mem_Ici.mpr (Nat.cast_nonneg (j+1)))
      (Nat.cast_le.mpr (Nat.le_succ j))
  intro j
  have g := c.2 (show (j:ℝ) ∈ Ici 0 from mem_Ici.mpr (Nat.cast_nonneg _))
    (show ((j+2:ℕ):ℝ) ∈ Ici 0 from mem_Ici.mpr (Nat.cast_nonneg _))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at g
  rw [show 1/2*(j:ℝ)+1/2*((j+2:ℕ):ℝ)=((j+1:ℕ):ℝ) by push_cast;ring] at g
  unfold knots
  linarith only [g]

theorem obstruction (hn : p 0=1) (hp : ∀ u ∈ Ici (0:ℝ), 0 < p u) (hm : AntitoneOn p (Ici 0))
    (hc : Continuous p) (c : ConvexOn ℝ (Ici 0) p) (hd : 1-p 1=ℓ) (hl : ℓ ≤ 0.05)
    (w : Contact (knots p) x z t e) (roots : Roots p x t e)
    (ha : 0 < x 0) (hb : 0 < x 1) (ref : ArcAssembly.Flat T E)
    (ent : ArcEntry.Entry ℓ (t 0) (e 0) (T 0) (E 0)) : False :=
  ArcAssembly.excludes (shape hn hp hm c hd hl) w (comparisons hc c w roots) ha hb ref ent

#print axioms before
#print axioms after
#print axioms comparisons
#print axioms shape
#print axioms obstruction
end
end Periodic.ArcSecant
