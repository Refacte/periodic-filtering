import QuarticCompose
import QuarticScaling
namespace Periodic.QuarticRetained
open QuarticMass QuarticRows QuarticChain QuarticScaling QuarticTaylor Set
noncomputable section
set_option maxHeartbeats 1600000
variable {X : ℕ → ℝ → ℝ} {V : ℕ → ℕ → ℝ → ℝ} {v u : ℝ}

/-- Entries V j i are the spatial derivatives of layer j, already
    evaluated on the moving site. X i are the derivatives of the site. -/
theorem local_loss (hu : 0 < u) (hv : 0 < v)
    (hf : ∀ j ≤ 3, ContDiffOn ℝ (↑(3-j:ℕ)+1) (V j 0) (uIcc 0 v))
    (hd : ∀ y ∈ uIoo 0 v, ∀ j i, j+i < 4 →
      HasDerivAt (V j i) (X 1 y*V j (i+1) y) y)
    (hdx : ∀ y ∈ uIoo 0 v, ∀ i, 1 ≤ i → i < 4 → HasDerivAt (X i) (X (i+1) y) y)
    (hV : ∀ y ∈ uIoo 0 v, ∀ j i, j+i ≤ 4 → |V j i y| ≤ space u j i)
    (hX : ∀ y ∈ uIoo 0 v, ∀ i, 1 ≤ i → i ≤ 4 → |X i y| ≤ jet u i) :
    |total (fun j => V j 0) v| ≤ R4*weight u*v^4 := by
  have h (j m : ℕ) (hm : j+m=4) (y : ℝ) (hy : y ∈ uIoo 0 v) :
      |iteratedDeriv m (V j 0) y| ≤ chain (space u j) (jet u) m :=
    QuarticCompose.major (V := V j) (X := X) (s := uIoo 0 v) (by rw [uIoo_of_le hv.le]; exact isOpen_Ioo) (by omega)
      (fun x hx i hi => hd x hx j i (by omega))
      (fun x hx i hi hi' => hdx x hx i hi (by omega))
      hy (fun i hi => hV y hy j i (by omega))
      (fun i hi hi' => hX y hy i hi (by omega))
  apply retained_loss hv hf
  · rw [← first hu]
    exact h 3 1 (by decide)
  · rw [← second hu]
    exact h 2 2 (by decide)
  · rw [← third hu]
    exact h 1 3 (by decide)
  · rw [← fourth hu]
    exact h 0 4 (by decide)

theorem pointwise {k i : ℕ} {R : ℝ} (hi : i < k) (hu : 0 < u) (hv : 0 < v)
    (hf : ∀ j ≤ 3, ContDiffOn ℝ (↑(3-j:ℕ)+1) (V j 0) (uIcc 0 v))
    (hd : ∀ y ∈ uIoo 0 v, ∀ j i, j+i < 4 →
      HasDerivAt (V j i) (X 1 y*V j (i+1) y) y)
    (hdx : ∀ y ∈ uIoo 0 v, ∀ i, 1 ≤ i → i < 4 → HasDerivAt (X i) (X (i+1) y) y)
    (hV : ∀ y ∈ uIoo 0 v, ∀ j i, j+i ≤ 4 → |V j i y| ≤ space u j i)
    (hX : ∀ y ∈ uIoo 0 v, ∀ i, 1 ≤ i → i ≤ 4 → |X i y| ≤ jet u i)
    (hR : |R| ≤ (A*u^2+B*v)*v^4) :
    |total (fun j => V j 0) v+R| ≤ QuarticLoss.bound v u k i :=
  QuarticLoss.kept hi (local_loss hu hv hf hd hdx hV hX) hR

#print axioms local_loss
#print axioms pointwise
end
end Periodic.QuarticRetained

