import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
namespace Periodic.EvenJensen
noncomputable section
open Real Finset
set_option maxHeartbeats 2200000

/-- Shifted full-cell first moments for an arbitrary finite exponential mixture.
The w's are its component first moments at the unshifted cell. -/
theorem shift {ι : Type*} [Fintype ι] {w r : ι → ℝ} {t q : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (he : ∑ i, w i * exp (-r i) = q) (hq : 0 < q)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (∑ i, w i * exp (-(r i*t))) ≤ exp (-(log (1/q)*t)) := by
  have h₀ : ∀ i ∈ (univ : Finset ι), 0 ≤ w i :=
    fun i _ => hw i
  have h₁ : ∑ i, w i = 1 := hs
  have h₂ : ∀ i ∈ (univ : Finset ι), exp (-r i) ∈ Set.Ici (0:ℝ) :=
    fun i _ => (exp_pos _).le
  have h := (Real.concaveOn_rpow ht ht').le_map_sum h₀ h₁ h₂
  simp only [smul_eq_mul,he] at h
  have E (i : ι) : exp (-r i) ^ t = exp (-(r i*t)) := by
    rw [Real.rpow_def_of_pos (exp_pos _),log_exp,neg_mul]
  simp_rw [E] at h
  rw [Real.rpow_def_of_pos hq] at h
  simpa only [one_div,log_inv,neg_mul,neg_neg] using h

#print axioms shift
end
end Periodic.EvenJensen
