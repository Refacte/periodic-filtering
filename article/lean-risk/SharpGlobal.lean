import SharpCost
import FiniteDual

namespace Periodic.SharpGlobal
noncomputable section
open Cubic FiniteDual Grid Frame
set_option maxHeartbeats 2200000
variable {δ D : ℝ}

def density (δ t : ℝ) : ℝ := 1+6*b δ*(max (1-t) 0 + max (t-3) 0)

theorem continuous (δ : ℝ) : Continuous (density δ) := by
  unfold density
  fun_prop

theorem pos (hd : valid δ) (t : ℝ) : 0 < density δ t := by
  have hb := (parameters hd).2.2.1
  have e : 0 ≤ max (1-t) 0 + max (t-3) 0 :=
    add_nonneg (le_max_right _ _) (le_max_right _ _)
  unfold density
  positivity

theorem cells (δ : ℝ) (i : ℕ) (hi : i < 4) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    density δ (↑i+t) = p δ i t := by
  interval_cases i
  · norm_num [density,p,affine]
    rw [max_eq_left (by linarith [ht.2] : 0 ≤ 1-t),
        max_eq_right (by linarith [ht.2] : t-3 ≤ 0)]
    ring
  · norm_num [density,p,affine]
    rw [max_eq_right (by linarith [ht.1] : -t ≤ 0),
        max_eq_right (by linarith [ht.2] : 1+t-3 ≤ 0)]
    right;ring
  · norm_num [density,p,affine]
    rw [max_eq_right (by linarith [ht.1] : 1-(2+t) ≤ 0),
        max_eq_right (by linarith [ht.2] : 2+t-3 ≤ 0)]
    right;ring
  · norm_num [density,p,affine]
    rw [max_eq_right (by linarith [ht.1] : 1-(3+t) ≤ 0),
        max_eq_left (by linarith [ht.1] : 0 ≤ t)]
    left; ring

theorem transfer (δ : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (F : Physical.Cells) (h : ∀ i : ℕ, i < 4 → ∀ t ∈ Set.Icc (0:ℝ) 1, f ((i:ℝ)+t) = F i t) :
    (∫ t in (0:ℝ)..((4:ℕ):ℝ), f t * density δ t) = Weak.value (p δ) F 4 := by
  rw [GlobalSum.apply_cells (continuous δ) hf 4 F h]
  apply Finset.sum_congr rfl
  intro i hi
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  exact congrArg (fun r => F i t * r) (cells δ i (Finset.mem_range.mp hi) t ht)

theorem primal_upper (δ : ℝ) {w : Path} (hw : Quartic.admits 4 w)
    (D : ℝ) (f : ℝ → ℝ) (hf : feasible 4 D f) :
    (∫ t in (0:ℝ)..((4:ℕ):ℝ), f t * density δ t) ≤ J (p δ) 4 D w := by
  rw [transfer δ hf.1.continuous (Physical.cells f) (fun _ _ _ _ => rfl)]
  exact Weak.weak (fun i _ => cont δ i) (FiniteDual.restrict hf.1 hf.2.1 4) hf.2.2 hw

theorem upper (hd : valid δ) (hD : 0 ≤ D) {w : Path} (hw : Quartic.admits 4 w) :
    optimum (density δ) 4 D ≤ J (p δ) 4 D w := by
  obtain ⟨_,f,_,_,_,_,_,H⟩ := strong (by norm_num : 1 ≤ (4:ℕ)) (continuous δ)
    (fun t _ => pos hd t) hD
  obtain ⟨hf,val,g,_⟩ := H D (min_le_left _ _) le_rfl
  rw [optimum,g.csSup_eq,← val]
  exact primal_upper δ hw D f hf

theorem attained (hd : valid δ) (hD : depth δ ≤ D) :
    IsGreatest (outputs (density δ) 4 D) (J (p δ) 4 D (x δ)) := by
  have c : ∀ i < 4, Continuous (p δ i) := fun i _ => cont δ i
  have q : ∀ i < 4, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < p δ i t := fun i _ => positive hd i
  have g := SharpGrid.pair hd hD
  obtain ⟨f,hf,hl,eq,hval⟩ := Glue.exists_signal (by decide : 1 ≤ (4:ℕ)) (Dual.joins c q g)
  refine ⟨⟨f,⟨hf,hl,?_⟩,?_⟩,?_⟩
  · intro i hi
    rw [hval i hi]
    exact g.box i hi
  · exact (transfer δ hf.continuous _ eq).trans (Dual.equality c q g)
  · rintro _ ⟨v,hv,rfl⟩
    exact primal_upper δ g.ends D v hv

/-- A quantitative strict gap for actual globally differentiable signals. -/
theorem gap (hd : valid δ) (hD : 0 ≤ D) (hs : D < depth δ) {W : ℝ} (hw : depth δ ≤ W) :
    optimum (density δ) 4 D + h δ*(depth δ-D)^2/3 ≤ optimum (density δ) 4 W := by
  unfold optimum
  rw [(attained hd hw).csSup_eq]
  exact le_trans (add_le_add_left (upper hd hD (SharpCost.feasible δ _)) _)
    (SharpCost.trial hd hD hs W)

/-- No universal clipping width below 1/16 works, even for a four-cell
record and continuous, strictly positive densities. -/
theorem sharp (hD : 0 ≤ D) (hs : D < 1/16) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, 0 < f t) ∧
      optimum f 4 D + (1/16-D)^2/48 < optimum f 4 (1/16) := by
  let δ := (1/16-D)/4
  have hd : valid δ := ⟨by unfold δ;linarith,by unfold δ;linarith⟩
  obtain ⟨_,h1,h2⟩ := depth_bounds hd
  have h3 : (1/16-D)/2 < depth δ-D := by unfold δ at h1;linarith
  have h4 : D < depth δ := by linarith
  have hh := (bounds hd).2.2.1
  have e : (1/16-D)^2/48 < h δ*(depth δ-D)^2/3 := by
    have p := pow_lt_pow_left₀ h3 (by linarith) (by decide : (2:ℕ) ≠ 0)
    have v := mul_lt_mul_of_pos_right hh (sq_pos_of_pos (sub_pos.mpr h4))
    linarith only [p,v]
  exact ⟨density δ,continuous δ,pos hd,lt_of_lt_of_le (add_lt_add_right e _) (gap hd hD h4 h2.le)⟩

#print axioms continuous
#print axioms pos
#print axioms cells
#print axioms transfer
#print axioms primal_upper
#print axioms upper
#print axioms attained
#print axioms gap
#print axioms sharp
end
end Periodic.SharpGlobal
