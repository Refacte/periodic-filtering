import Worst
import AllWidths

namespace Periodic.TheoremFour
noncomputable section
open Grid Quartic Horizon Model Realization
set_option maxHeartbeats 1500000
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k B : ℕ} {x : Grid.Path} {A : ℝ}

/-- The two excesses are specified by actual estimation errors.
The finite benchmark in ε uses the actual strip and differentiable signals. -/
theorem comparison (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hB : 8*k ≤ B) (hA : 0 ≤ A)
    (hx : admits (5*k) x) :
    let p := Hat.profile s a l
    let b := coeff s a l k x
    let q := Hat.recent s a l k
    let ε := Objective.J q x (2*A) - FiniteDual.optimum q (5*k) (2*A)
    ∃ R H : ℝ, IsLeast {v | Radius.bounds Model.signal (target p) A v} (A+R) ∧
      IsGreatest (Worst.outcomes p b A) (A+H) ∧
      (∀ (f : ℝ → ℝ) (e : ℕ → ℝ), Model.signal f → (∀ j, |e j| ≤ A) →
        Summable (fun j : ℕ => b j * (f j + e j))) ∧
      Certified.realized s a l k B x ∧ 0 < R ∧ 0 ≤ ε ∧
      0 ≤ H - R ∧ H - R ≤ 16426902868879469541382521330826864370 * (R/(k:ℝ)^4+ε) := by
  have hD : 0 ≤ 2*A := by positivity
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := AllWidths.comparison ha hl hn hk hB hD x hx
  obtain ⟨_,_,_,_,e⟩ := AllWidths.target ha hl hn hk hD
  dsimp only
  rw [← e]
  exact ⟨_,_,Model.recovery ha hl hn hA,Worst.exact ha hl hn hk hx hA,
    fun _ _ hf he => Worst.summable ha hl hn hk hx hf he,h₁,h₂,h₃,h₄,h₅⟩

theorem algorithm (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hB : 8 ≤ B) (hA : 0 ≤ A) :
    let m := B/8
    let p := Hat.profile s a l
    let q := Hat.recent s a l m
    ∃ x R H, admits (5*m) x ∧ Objective.J q x (2*A) = FiniteDual.optimum q (5*m) (2*A) ∧
      IsLeast {v | Radius.bounds Model.signal (target p) A v} (A+R) ∧
      IsGreatest (Worst.outcomes p (coeff s a l m x) A) (A+H) ∧
      Certified.realized s a l m B x ∧ 0 < R ∧
      0 ≤ H - R ∧ H - R ≤ 16426902868879469541382521330826864370 * R / (m:ℝ)^4 := by
  have hk : 1 ≤ B/8 := by omega
  have hD : 0 ≤ 2*A := by positivity
  obtain ⟨x,hx,ex,g,t,u,v⟩ := AllWidths.exact_filter ha hl hn hk (show 8*(B/8) ≤ B by omega) hD
  obtain ⟨_,_,_,_,e⟩ := AllWidths.target ha hl hn hk hD
  exact ⟨x,_,_,hx,ex.trans e,Model.recovery ha hl hn hA,Worst.exact ha hl hn hk hx hA,g,t,u,v⟩

#print axioms comparison
#print axioms algorithm
end
end Periodic.TheoremFour

