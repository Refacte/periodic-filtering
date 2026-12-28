import Transpose118
namespace Filter118.Eliminate
open Filter118.Transpose
variable {E F T : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

-- f is on the right of the stationary equation. Boundary zB is independent of t.
variable (U : ℕ → E →ₗ[ℝ] E) (H : E →ₗ[ℝ] T) (G : T →ₗ[ℝ] T)
  (D : T →ₗ[ℝ] E) (n : ℕ)

theorem reduce (x z : ℕ → E) (zB : E) (t f : T)
    (h : ∀ i < n, x i = z i + U i (x (i+1)))
    (ht : x n = zB + D t) (hf : G t + H (x 0) = f) :
    G t + row U H n (D t) =
      f - ((∑ i ∈ Finset.range n, row U H i (z i)) + row U H n zB) := by
  rw [← hf, expansion U H x z n h, ht, map_add]
  abel

variable (L A : T →ₗ[ℝ] F)

theorem output (x z : ℕ → E) (zB : E) (t f : T)
    (h : ∀ i < n, x i = z i + U i (x (i+1)))
    (ht : x n = zB + D t) (hf : G t + H (x 0) = f)
    (ha : ∀ w, L w = A (G w) + row U (A.comp H) n (D w)) :
    L t = A f - ((∑ i ∈ Finset.range n, row U (A.comp H) i (z i)) +
                    row U (A.comp H) n zB) := by
  have hh := expansion U (A.comp H) x z n h
  rw [ht,map_add,LinearMap.comp_apply] at hh
  rw [ha, ← hf, map_add, hh]
  abel

theorem error (x z : ℕ → E) (zB : E) (t f : T)
    (h : ∀ i < n, x i = z i + U i (x (i+1)))
    (ht : x n = zB + D t) (hf : G t + H (x 0) = f)
    (ha : ∀ w, L w = A (G w) + row U (A.comp H) n (D w))
    (p q : ℝ) (d : ℕ → ℝ)
    (h0 : ‖A f‖ ≤ p) (hb : ‖row U (A.comp H) n zB‖ ≤ q)
    (hi : ∀ i < n, ‖row U (A.comp H) i (z i)‖ ≤ d i) :
    ‖L t‖ ≤ p + ((∑ i ∈ Finset.range n, d i) + q) := by
  rw [output U H G D n L A x z zB t f h ht hf ha]
  refine (norm_sub_le _ _).trans (add_le_add h0 ?_)
  refine (norm_add_le _ _).trans (add_le_add ?_ hb)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi' => hi i (Finset.mem_range.mp hi'))

#print axioms reduce
#print axioms output
#print axioms error
end Filter118.Eliminate
