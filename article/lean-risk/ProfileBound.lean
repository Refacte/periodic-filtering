import ProfileLaw
import ProfileArcs
import ArcBoxes
namespace Periodic.ProfileBound
noncomputable section
open Set ProfileUnique ProfileLaw
set_option maxHeartbeats 2800000

variable {r : ℝ} {x : ℕ → ℝ}

theorem arcs (h : Solution r x) (n : ℕ) :
    T x n ∈ Ioo (if n=0 then (0.314:ℝ) else 0.22) (if n=0 then (0.315:ℝ) else 0.27) ∧
    E x n ∈ Ioo (if n=0 then (0.248:ℝ) else 0.245) (if n=0 then (0.249:ℝ) else 0.255) := by
  have a := ProfileArcs.enclosure n (ordinates h n).2 (ordinates h (n+1)).2
     (ordinates h n).1 (ordinates h (n+1)).1
  unfold T E
  by_cases hn : n = 0 <;>
    norm_num [hn,ProfileArcs.lo,ProfileArcs.hi,ProfileArcs.el,ProfileArcs.eu,mem_Ioo] at a ⊢ <;>
    rcases a with ⟨⟨f,g⟩,d,e⟩ <;> refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [f,g,d,e]

theorem excludes {ℓ : ℝ} {t e k : ℕ → ℝ} (h : Solution r x)
    (hl : 0 ≤ ℓ) (hx : 0.30*ℓ < -(e 0-E x 0)) (hr : |t 0-T x 0| ≤ 0.43*(-(e 0-E x 0)))
    (hs : ∀ j : ℕ, (j:ℝ)*ℓ ≤ 0.20 →
    (0.11 ≤ t j ∧ t j ≤ 0.365) ∧ (0.18 ≤ e j ∧ e j ≤ 0.27) ∧
    (0.11 ≤ t (j+1) ∧ t (j+1) ≤ 0.365) ∧ (0.18 ≤ e (j+1) ∧ e (j+1) ≤ 0.27) ∧
    (0 ≤ k j-1 ∧ k j-1 ≤ 1.125*ℓ) ∧
    (j=0 → 0.30 ≤ t j ∧ t j ≤ 0.325 ∧ e j ≤ 0.249 ∧ k j-1 ≤ 0.77*ℓ) ∧
    (1-t (j+1))^2=(t j)^2+2*e j-(e j)^2+(e (j+1))^2 ∧
    t (j+1)*(1-e (j+1))=k j*e j*(1-t j)) : False := by
  apply ArcBoxes.excludes (k:=k) hl hx hr
  intro j hj
  obtain ⟨ht,he,ha,hb,hk,h0,h1,h2⟩ := hs j hj
  obtain ⟨r1,r2⟩ := flat h j
  have ref := arcs h j
  have hh := arcs h (j+1)
  simp only [Nat.succ_ne_zero, if_false,mem_Ioo] at hh
  refine ⟨ht,he,ha,hb,?_,?_,⟨hh.1.1.le,hh.1.2.le⟩,⟨hh.2.1.le,hh.2.2.le⟩,hk,h0,h1,r1,h2,r2⟩
  · by_cases hj0 : j = 0
    · simp only [hj0, if_true,mem_Ioo] at ref
      rw [hj0]
      have h3 := (h0 hj0).2.1
      rw [hj0] at h3
      constructor <;> linarith only [ref.1.1,ref.1.2,h3]
    · simp only [hj0, if_false,mem_Ioo] at ref
      constructor <;> linarith only [ref.1.1,ref.1.2,ht.2]
  · by_cases hj0 : j = 0 <;> simp only [hj0, if_true, if_false,mem_Ioo] at ref ⊢ <;>
      constructor <;> linarith only [ref.2.1,ref.2.2]

#print axioms arcs
#print axioms excludes
end
end Periodic.ProfileBound
