import QuarticScaling
namespace Periodic.QuarticOmitted
open QuarticMass QuarticRows QuarticChain QuarticScaling QuarticLoss
noncomputable section
set_option maxHeartbeats 1400000
variable {X : ℕ → ℝ} {V : ℕ → ℕ → ℝ} {v u : ℝ} {k i : ℕ}

theorem divided {a b c : ℝ} (h : |a| ≤ b) (hc : 0 ≤ c) : |a/c| ≤ b/c := by
  rw [abs_div,abs_of_nonneg hc]
  exact div_le_div_of_nonneg_right h hc

theorem coeff_bound (hV : ∀ j m, j+m ≤ 3 → |V j m| ≤ space u j m)
    (hX : ∀ i, 1 ≤ i → i ≤ 3 → |X i| ≤ jet u i) (hi : i ≤ 3) :
    |coeff V X i| ≤ coeff (space u) (jet u) i := by
  have h (j m : ℕ) (hm : j+m ≤ 3) :
      |chain (V j) X m| ≤ chain (space u j) (jet u) m :=
    QuarticChain.bound (by omega) (fun n hn => hV j n (by omega))
      (fun n hn hn' => hX n hn (by omega))
  interval_cases i
  · exact h 0 0 (by decide)
  · exact QuarticChain.add (h 1 0 (by decide)) (h 0 1 (by decide))
  · exact QuarticChain.add (QuarticChain.add (h 2 0 (by decide)) (h 1 1 (by decide)))
      (divided (h 0 2 (by decide)) (by norm_num : (0:ℝ) ≤ 2))
  · exact QuarticChain.add (QuarticChain.add
      (QuarticChain.add (h 3 0 (by decide)) (h 2 1 (by decide)))
      (divided (h 1 2 (by decide)) (by norm_num : (0:ℝ) ≤ 2)))
      (divided (h 0 3 (by decide)) (by norm_num : (0:ℝ) ≤ 6))

def error (V : ℕ → ℕ → ℝ) (X : ℕ → ℝ) (v : ℝ) :=
  -(coeff V X 0 + coeff V X 1*v + coeff V X 2*v^2 + coeff V X 3*v^3)

theorem omitted_loss (hu : 0 < u) (hv : 0 ≤ v) (hc : u^2 ≤ 3*v)
    (hV : ∀ j m, j+m ≤ 3 → |V j m| ≤ space u j m)
    (hX : ∀ i, 1 ≤ i → i ≤ 3 → |X i| ≤ jet u i) :
    |error V X v| ≤ Rc*weight u*v^4 := by
  have h0 := coeff_bound hV hX (by decide : 0 ≤ 3)
  have h1 := coeff_bound hV hX (by decide : 1 ≤ 3)
  have h2 := coeff_bound hV hX (by decide : 2 ≤ 3)
  have h3 := coeff_bound hV hX (by decide : 3 ≤ 3)
  rw [one hu] at h1
  rw [two hu] at h2
  rw [three hu] at h3
  rw [error,abs_neg]
  exact cut hv hc h0 h1 h2 h3

theorem pointwise (hi : k ≤ i) (hu : 0 < u) (hv : 0 ≤ v) (hc : u^2 ≤ 3*v)
    (hV : ∀ j m, j+m ≤ 3 → |V j m| ≤ space u j m)
    (hX : ∀ i, 1 ≤ i → i ≤ 3 → |X i| ≤ jet u i) :
    |error V X v| ≤ QuarticLoss.bound v u k i :=
  missing hi (omitted_loss hu hv hc hV hX)

#print axioms divided
#print axioms coeff_bound
#print axioms omitted_loss
#print axioms pointwise
end
end Periodic.QuarticOmitted

