import Envelope71
import Margins71

namespace FilterRolle
open Finset
/-- A normalized bank with exactly 2n−1 positive simple roots, for every n ≥ 1.
No analytical or numerical inequalities are assumed. -/
theorem exactSharpness (n : ℕ) (hn : 0 < n) :
    ∃ t : Finset ℝ, t.card = 2*n-1 ∧
      (∀ u : ℝ, u ∈ t ↔ 0 < u ∧
        lagThree (range n) (fun j => 64^j) (fun _ => 1/(n : ℝ)) u = 0) ∧
      (∀ u ∈ t, deriv (lagThree (range n) (fun j => 64^j)
        (fun _ => 1/(n : ℝ))) u ≠ 0) ∧
      (∀ i < 2*n-1, ∃ u ∈ t, test64 n i < u ∧ u < test64 n (i+1)) :=
  attain64 envelope71 marginOne marginFive hn (by positivity)

#print axioms exactSharpness
end FilterRolle
