import SharpGlobal

namespace Periodic.UnitSharp
noncomputable section
open FiniteDual SharpGlobal Cubic
set_option maxHeartbeats 1600000
variable {N : ℕ} {D δ : ℝ}

theorem scale {p : ℝ → ℝ} (hn : 1 ≤ N) (hp : Continuous p)
    (hq : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t) (hd : 0 ≤ D) {M : ℝ} (hm : 0 < M) :
    optimum (fun t => p t / M) N D = optimum p N D / M := by
  obtain ⟨_,f,_,_,_,_,_,h⟩ := strong hn hp hq hd
  obtain ⟨hf,e,g,_⟩ := h D (min_le_left _ _) le_rfl
  have r (u : ℝ → ℝ) :
      (∫ t in (0:ℝ)..(N:ℝ), u t * (p t / M)) = (∫ t in (0:ℝ)..(N:ℝ), u t * p t)/M := by
    simp only [← mul_div_assoc,intervalIntegral.integral_div]
  have a : IsGreatest (outputs (fun t => p t / M) N D) (optimum p N D / M) := by
    refine ⟨⟨f,hf,?_⟩,?_⟩
    · rw [r,e,optimum,g.csSup_eq]
    rintro _ ⟨u,hu,rfl⟩
    rw [r,optimum,g.csSup_eq]
    exact div_le_div_of_nonneg_right (g.2 ⟨u,hu,rfl⟩) hm.le
  exact a.csSup_eq

theorem mass (δ : ℝ) : (∫ t in (0:ℝ)..4, density δ t) = 4+6*b δ := by
  have v := SharpGlobal.transfer δ (f:=fun _ => 1) continuous_const (fun _ _ => 1)
    (fun _ _ _ _ => rfl)
  have w (c u : ℝ) : (∫ t in (0:ℝ)..1, affine c u t) = c + 3*u := by
    change Physical.primitive (affine c u) 1 = _
    rw [primitive_one]
    ring
  norm_num [Weak.value,Finset.sum_range_succ,Physical.mass,Cubic.p,w] at v
  rw [v]
  ring

theorem budget (hd : valid δ) : (4+6*b δ)*δ ≤ 3 := by
  obtain ⟨_,h₁,_,h₂⟩ := parameters hd
  have a : 0 < 1+δ := by linarith [hd.1]
  have w := mul_nonneg hd.1.le (show 0 ≤ 2-4*δ by linarith [hd.2])
  apply le_of_mul_le_mul_right _ a
  nlinarith only [h₁,h₂,w]

/-- The sharp obstruction persists at unit mass with an explicit cubic gap. -/
theorem sharp (hD : 0 ≤ D) (hs : D < 1/16) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ t, 0 < f t) ∧ (∫ t in (0:ℝ)..4, f t) = 1 ∧
      optimum f 4 D + (1/16-D)^3/576 < optimum f 4 (1/16) := by
  let δ := (1/16-D)/4
  have hd : valid δ := ⟨by unfold δ;linarith,by unfold δ;linarith⟩
  let M := 4+6*b δ
  have hm : 0 < M := by unfold M; linarith [(parameters hd).2.2.1]
  have hp := SharpGlobal.continuous δ
  have hq : ∀ t ∈ Set.Ioo (0:ℝ) ((4:ℕ):ℝ), 0 < density δ t := fun t _ => pos hd t
  refine ⟨fun t => density δ t / M,hp.div_const M,fun t => div_pos (pos hd t) hm,?_,?_⟩
  · rw [intervalIntegral.integral_div,mass,div_self hm.ne']
  rw [scale (by decide) hp hq hD hm,scale (by decide) hp hq (by norm_num) hm]
  obtain ⟨_,h1,h2⟩ := depth_bounds hd
  have h3 : (1/16-D)/2 < depth δ-D := by unfold δ at h1;linarith
  have h4 : D < depth δ := by linarith
  have hh := (bounds hd).2.2.1
  have e : (1/16-D)^2/48 < h δ*(depth δ-D)^2/3 := by
    have p := pow_lt_pow_left₀ h3 (by linarith) (by decide : (2:ℕ) ≠ 0)
    have v := mul_lt_mul_of_pos_right hh (sq_pos_of_pos (sub_pos.mpr h4))
    linarith only [p,v]
  have j : M*((1/16-D)/4) ≤ 3 := budget hd
  have k : (1/16-D)^3/576 ≤ ((1/16-D)^2/48)/M := by
    apply (le_div_iff₀ hm).2
    linarith only [mul_le_mul_of_nonneg_right j (sq_nonneg (1/16-D))]
  apply lt_of_le_of_lt (add_le_add le_rfl k)
  rw [← add_div]
  exact (div_lt_div_iff_of_pos_right hm).2
    (lt_of_lt_of_le (add_lt_add_right e _) (gap hd hD h4 h2.le))

#print axioms scale
#print axioms mass
#print axioms budget
#print axioms sharp
end
end Periodic.UnitSharp
