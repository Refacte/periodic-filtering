import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Abel

namespace Filter120.Pair
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E]

-- f is the signed transported source, h the transported remainder.
theorem telescope (h f : ℕ → E) (eq : ∀ j, h j = f j + h (j+1))
    (n : ℕ) : h 0 - (∑ j ∈ Finset.range n, f j) = h n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih, eq n]
    abel

theorem recover [ContinuousSub E] (h f : ℕ → E) (eq : ∀ j, h j = f j + h (j+1))
    (lim : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, f j) atTop (𝓝 (h 0)) := by
  have hs : (fun n => ∑ j ∈ Finset.range n, f j) = fun n => h 0 - h n := by
    funext n
    rw [← telescope h f eq n]
    abel
  rw [hs]
  simpa using (tendsto_const_nhds (x := h 0)).sub lim

#print axioms telescope
#print axioms recover
end Filter120.Pair
