import InverseIteration
namespace Periodic.GridForward
noncomputable section
set_option maxHeartbeats 1000000
variable {v x y z δ t a b : ℝ}

def F (v x : ℝ) := x + (x^2+v)/2

theorem contract (hx : -1 ≤ x) (hy : y ≤ 0) (h : x ≤ y) :
    0 ≤ F v y - F v x ∧ F v y - F v x ≤ y-x := by
  unfold F
  have h₁ : 0 ≤ (2+x+y)*(y-x) := mul_nonneg (by linarith) (by linarith)
  have h₂ : (x+y)*(y-x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  constructor <;> linarith only [h₁,h₂]

theorem step (hx : -1 ≤ x) (hy : y ≤ 0) (h : x ≤ y)
    (hL : x ≤ z) (hF : F v x - δ ≤ z) (hU : z ≤ F v x) :
    -1 ≤ z ∧ z ≤ F v y ∧ F v y-z ≤ y-x+δ := by
  obtain ⟨h₀,h₁⟩ := contract (v := v) hx hy h
  refine ⟨hx.trans hL,?_,?_⟩ <;> linarith only [h₀,h₁,hF,hU]

theorem end_error {x y : ℕ → ℝ} {n : ℕ}
    (hx : x 0 = -1) (hy : y 0 = -1) (hz : ∀ i < n, y i ≤ 0)
    (he : ∀ i < n, y (i+1) = F v (y i))
    (hL : ∀ i < n, x i ≤ x (i+1)) (hF : ∀ i < n, F v (x i) - δ ≤ x (i+1))
    (hU : ∀ i < n, x (i+1) ≤ F v (x i)) :
    -1 ≤ x n ∧ x n ≤ y n ∧ y n - x n ≤ n*δ := by
  induction n with
  | zero => simp [hx,hy]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (fun i h => hz i (by omega)) (fun i h => he i (by omega))
      (fun i h => hL i (by omega)) (fun i h => hF i (by omega)) (fun i h => hU i (by omega))
    obtain ⟨e,f,g⟩ := step a (hz n (by omega)) b (hL n (by omega)) (hF n (by omega)) (hU n (by omega))
    rw [he n (by omega)]
    refine ⟨e,f,?_⟩
    push_cast
    linarith only [c,g]

def clamp (a b x : ℝ) := max a (min b x)

theorem stable (h : |x-y| ≤ δ) : |clamp a b x-clamp a b y| ≤ δ := by
  unfold clamp
  have hp := (abs_nonneg _).trans h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  apply abs_le.mpr
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

#print axioms contract
#print axioms step
#print axioms end_error
#print axioms stable
end
end Periodic.GridForward
