import Frame

namespace Periodic.Radius
noncomputable section

/-- A single rule for every signal and every admissible error sequence. -/
def bounds (signal : (ℝ → ℝ) → Prop) (target : (ℝ → ℝ) → ℝ) (A V : ℝ) :=
  ∃ R : (ℕ → ℝ) → ℝ, ∀ f, signal f → ∀ e : ℕ → ℝ, (∀ j, |e j| ≤ A) →
    |R (fun j => f j + e j) - target f| ≤ V

def compatible (signal : (ℝ → ℝ) → Prop) (target : (ℝ → ℝ) → ℝ)
    (A : ℝ) (y : ℕ → ℝ) : Set ℝ :=
  {t | ∃ f, signal f ∧ (∀ j : ℕ, |f j - y j| ≤ A) ∧ target f = t}

/-- Only values at possible observations matter. -/
def recover (signal : (ℝ → ℝ) → Prop) (target : (ℝ → ℝ) → ℝ)
    (A V : ℝ) (y : ℕ → ℝ) := sSup (compatible signal target A y) - V

variable {signal : (ℝ → ℝ) → Prop} {target : (ℝ → ℝ) → ℝ} {A V : ℝ}

theorem guarantee (hu : ∀ f g, signal f → signal g →
    (∀ j : ℕ, |f j - g j| ≤ 2*A) → target f - target g ≤ 2*V)
    {f : ℝ → ℝ} (hf : signal f) {y : ℕ → ℝ} (hy : ∀ j : ℕ, |f j - y j| ≤ A) :
    |recover signal target A V y - target f| ≤ V := by
  have ht : target f ∈ compatible signal target A y := ⟨f,hf,hy,rfl⟩
  have hb : ∀ t ∈ compatible signal target A y, t ≤ target f + 2*V := by
    rintro _ ⟨g,hg,hy',rfl⟩
    have h := hu g f hg hf (fun j => by
      have h₁ := abs_le.mp (hy j)
      have h₂ := abs_le.mp (hy' j)
      exact abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith
  have hl := le_csSup (s := compatible signal target A y) ⟨_,hb⟩ ht
  have hr := csSup_le (s := compatible signal target A y) ⟨_,ht⟩ hb
  unfold recover
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A rule with error at most V exists exactly when indistinguishable
pairs of inputs have target values at most 2V apart. -/
theorem characterization : bounds signal target A V ↔
    ∀ f g, signal f → signal g → (∀ j : ℕ, |f j - g j| ≤ 2*A) →
      target f - target g ≤ 2*V := by
  constructor
  · rintro ⟨R,hR⟩ f g hf hg h
    let y : ℕ → ℝ := fun j => (f j + g j)/2
    have h₁ : |R y - target f| ≤ V := by
      have e := hR f hf (fun j => y j - f j) (fun j => by
        have h' := abs_le.mp (h j)
        dsimp [y]
        exact abs_le.mpr ⟨by linarith,by linarith⟩)
      simpa only [add_sub_cancel] using e
    have h₂ : |R y - target g| ≤ V := by
      have e := hR g hg (fun j => y j - g j) (fun j => by
        have h' := abs_le.mp (h j)
        dsimp [y]
        exact abs_le.mpr ⟨by linarith,by linarith⟩)
      simpa only [add_sub_cancel] using e
    linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2]
  · intro hu
    refine ⟨recover signal target A V,fun f hf e he => guarantee hu hf ?_⟩
    intro j
    simpa using he j

theorem minimax (hu : ∀ f g, signal f → signal g →
    (∀ j : ℕ, |f j - g j| ≤ 2*A) → target f - target g ≤ 2*V)
    (hl : ∀ v < V, ∃ f g, signal f ∧ signal g ∧ (∀ j : ℕ, |f j| ≤ A) ∧
      (∀ j : ℕ, |g j| ≤ A) ∧ 2*v ≤ target f - target g) :
    IsLeast {r : ℝ | bounds signal target A r} V := by
  refine ⟨characterization.mpr hu,?_⟩
  intro r hr
  by_contra! h
  obtain ⟨v,hrv,hv⟩ := exists_between h
  obtain ⟨f,g,hf,hg,hf',hg',e⟩ := hl v hv
  have hb := characterization.mp hr f g hf hg (fun j => by
    have h₁ := abs_le.mp (hf' j)
    have h₂ := abs_le.mp (hg' j)
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  linarith

#print axioms guarantee
#print axioms characterization
#print axioms minimax
end
end Periodic.Radius
