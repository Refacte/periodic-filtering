import FaceRestore
namespace Periodic.FaceBack
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

open KernelLimit UniPoint
theorem step (h : Regular p) (g : Limit p x z) (i : ℕ) (hx : x (i+1) = y (i+1))
    (he : ∀ t ∈ Icc (0:ℝ) 1,
      |val p i x t + val p i y t| = |val p i x t| + |val p i y t|) :
    x i = y i := by
  let f := val p i x
  let q := val p i y
  have hc := (cval h i x).add (cval h i y)
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      0 ≤ f t ∧ 0 ≤ q t ∨ f t ≤ 0 ∧ q t ≤ 0 :=
    (abs_add_eq_add_abs_iff _ _).mp (he t ht)
  obtain ⟨a,ha,hf⟩ := low h g i
  have hf' : f a < 0 := hf
  have hn : f a + q a < 0 := by
    rcases hs a (Ioo_subset_Icc_self ha) with w | w <;> linarith
  have hex : ∃ t ∈ Ioo (0:ℝ) 1, f t+q t = 0 := by
    rcases high h g i with w|w
    · have h₀ : 0 < f 0 := w.trans_eq (values _ _ _).1.symm
      have hp : 0 < f 0 + q 0 := by
        rcases hs 0 ⟨le_rfl,zero_le_one⟩ with v | v <;> linarith
      obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo' ha.1.le hc.continuousOn
        (show (0:ℝ) ∈ Ioo (f a + q a) (f 0 + q 0) from ⟨hn,hp⟩)
      exact ⟨t,⟨ht.1,ht.2.trans ha.2⟩,ht'⟩
    · have h₀ : 0 < f 1 := w.trans_eq (values _ _ _).2.symm
      have hp : 0 < f 1 + q 1 := by
        rcases hs 1 ⟨zero_le_one,le_rfl⟩ with v | v <;> linarith
      obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo ha.2.le hc.continuousOn
        (show (0:ℝ) ∈ Ioo (f a + q a) (f 1 + q 1) from ⟨hn,hp⟩)
      exact ⟨t,⟨ha.1.trans ht.1,ht.2⟩,ht'⟩
  obtain ⟨t,ht,eq⟩ := hex
  have same : f t = q t := by
    rcases hs t (Ioo_subset_Icc_self ht) with w|w <;> linarith
  unfold f q val kernel at same
  rw [hx] at same
  exact mul_right_cancel₀ (sub_pos.mpr ht.2).ne' (by linarith only [same])


#print axioms step
end
end Periodic.FaceBack
