import Sites
import CheapBank
import Conclusion

namespace Periodic.ChordCost
noncomputable section
open Setup Grid Theory Bank Quartic
set_option maxHeartbeats 1200000
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k : ℕ} {D R : ℝ}

def mass (d : Data) : Path := fun j => 4 * d.cell j 0 0 + |ideal d j|

theorem point (hk : 1 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (D : ℝ) (b : Bool) (j : ℕ) :
    0 ≤ mass (book ha hl b hk D) j ∧
    mass (book ha hl b hk D) j ≤ 19/32 * Hat.profile s a l j := by
  have h₀ : 0 ≤ A (slow s l) a l b k j := (book ha hl b hk D).nonneg j
  have h₁ : A (slow s l) a l b k j ≤ A s a l b k j :=
    (between ha hl b k j le_rfl).1
  have h₂ : A s a l b k j ≤ Hat.profile s a l j :=
    mul_le_of_le_one_left (positive ha l j) (wt_range b k j).2
  have h₃ : 0 ≤ Local.normCell (K (prof s a l b k) j 0 0) 0 0 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  change 0 ≤ 4 * Link.integral (prof s a l b k) j 0 0 +
    |3/32 * A (slow s l) a l b k j| ∧
    4 * Link.integral (prof s a l b k) j 0 0 +
    |3/32 * A (slow s l) a l b k j| ≤ _
  rw [represent _ _ 0 0, sub_zero, abs_of_nonneg (mul_nonneg (by norm_num) h₀)]
  constructor <;> linarith only [h₀,h₁,h₂,h₃,sag ha hl b k j]

theorem bound (hk : 1 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (D : ℝ) (b : Bool) :
    Summable (mass (book ha hl b hk D)) ∧
    rest (mass (book ha hl b hk D)) k ≤ 19/32 * total s a l := by
  have h := CheapBank.shifts s a l hl
  have g := h.summable.mul_left (19/32:ℝ)
  have c : ∀ i : ℕ, mass (book ha hl b hk D) (i+1) ≤
      19/32 * Hat.profile s a l ((i:ℝ)+1) := by
    intro i
    simpa only [Nat.cast_add, Nat.cast_one] using (point hk ha hl D b (i+1)).2
  have hm := Summable.of_nonneg_of_le (fun i => (point hk ha hl D b (i+1)).1) c g
  have hs : Summable (mass (book ha hl b hk D)) := (summable_nat_add_iff 1).mp hm
  refine ⟨hs,(Grid.drop hs (fun i => (point hk ha hl D b i).1) hk).trans ?_⟩
  exact (hm.tsum_le_tsum c g).trans_eq (h.mul_left _).tsum_eq

theorem chord (hk : 1 ≤ k) (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hD : 0 ≤ D) (hs : total s a l ≤ 32*R) (b : Bool) :
    Nonempty (Chord (book ha hl b hk D) k R) := by
  obtain ⟨hf,ht⟩ := bound hk ha hl D b
  have hp := rest_nonneg (fun j => (point hk ha hl D b j).1) k
  refine Conclusion.from_chords _ _ _ (fun j => K (prof s a l b k) j 0 0)
    (fun j => (kernel (cont s a l b k) j 0 0).cont) ?_
    (le_min hD (by norm_num)) hf ?_
  · intro j x y
    simpa only [sub_zero] using represent (prof s a l b k) j 0 0 x y
  · change rest (mass (book ha hl b hk D)) k ≤ _
    linarith only [hp,ht,hs]

#print axioms point
#print axioms bound
#print axioms chord
end
end Periodic.ChordCost
