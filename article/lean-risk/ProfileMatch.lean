import ProfileBound
import ArcPhysical
namespace Periodic.ProfileMatch
noncomputable section
open Set ProfileUnique ProfileLaw ArcSigns ArcPhysical
set_option maxHeartbeats 2800000

variable {r : ℝ} {x : ℕ → ℝ}

theorem reference (h : Solution r x) : ArcAssembly.Flat (T x) (E x) := by
  refine ⟨?_,?_,fun j => (flat h j).1,fun j => (flat h j).2⟩
  · intro j
    have b := (ProfileBound.arcs h (j+1)).1
    simp only [Nat.succ_ne_zero, if_false,mem_Ioo] at b
    exact ⟨b.1.le,b.2.le⟩
  · intro j
    have b := (ProfileBound.arcs h j).2
    by_cases g : j=0 <;> simp only [g, if_true,if_false,mem_Ioo] at b ⊢ <;>
      constructor <;> linarith only [b.1,b.2]

theorem product (h : Solution r x) : 0.23621 ≤ T x 0 * (1-E x 0) := by
  rw [← (cell h 0).1]
  refine le_trans ?_ ((ordinates h 0).2.1)
  rw [show ProfileList.L 0 = 2362192675596636503869986716 by decide +kernel]
  norm_num [ProfileD.v]

theorem obstruction {p : ℝ → ℝ} {y z : ℕ → ℝ} {t e ℓ : ℝ}
    (h : Solution r x)
    (hn : p 0=1) (hp : ∀ u ∈ Ici (0:ℝ), 0 < p u) (hm : AntitoneOn p (Ici 0))
    (hc : Continuous p) (c : ConvexOn ℝ (Ici 0) p) (hd : 1-p 1=ℓ) (hl : ℓ ≤ 0.05)
    (g : Chain p y z)
    (neg : ∀ j, ∃ u ∈ Ioo (0:ℝ) 1, ArcSecant.K p y j u < 0)
    (ha : 0 < y 0) (hb : 0 < y 1)
    (h₀ : Arcs (Physical.cells p 0) (y 0) (y 1) t e)
    (ht : t ∈ Icc (0.30:ℝ) 0.325) (he : e ∈ Icc (0.234:ℝ) 0.27)
    (secant : T x 0*(1-E x 0)*(3+1.256*ℓ) < t*(1-e)*(3-ℓ*(1+t-e)))
    (balance : (1-T x 0)^2-E x 0^2 < (1-t)^2-e^2) : False := by
  have b := ProfileBound.arcs h 0
  simp only [if_true,mem_Ioo] at b
  have l0 := hm (show (0:ℝ) ∈ Ici 0 by norm_num) (show (1:ℝ) ∈ Ici 0 by norm_num) zero_le_one
  exact ArcPhysical.obstruction hn hp hm hc c hd hl g neg ha hb h₀ (reference h)
    ⟨ht.1,ht.2,he.1,he.2,b.1.1.le,b.1.2.le,b.2.1.le,b.2.2.le,
      by linarith only [l0,hd,hn],product h,secant,balance⟩

#print axioms reference
#print axioms product
#print axioms obstruction
end
end Periodic.ProfileMatch
