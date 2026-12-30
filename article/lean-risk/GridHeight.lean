import GridLog
namespace Periodic.GridHeight
noncomputable section
open Real
set_option maxHeartbeats 1200000
variable {a b v δ E u : ℝ}

theorem small (ha : 0 < a) (hb : 0 < b) (h2 : b ≤ 2)
    (h : log a - log b ≤ E) (h0 : 0 ≤ E) (hE : E ≤ 1/2) :
    a-b ≤ 4*E := by
  have h1 := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h1
  have h3 : 1-E ≤ b/a := by linarith
  have h4 := (le_div_iff₀ ha).mp h3
  have h5 : a ≤ 4 := by nlinarith only [ha,hE,h2,h4]
  nlinarith only [h4,h5,h0]

theorem initial (ha : 0 < a) (hb : 0 < b) (h : a ≤ 2*u*(1+8*δ))
    (hl : 2*u-2 ≤ b) (hd : 0 ≤ δ)
    (hg : 1 ≤ u*δ) (hd' : δ ≤ 1/10) :
    log a - log b ≤ 10*δ := by
  have h1 : 0 ≤ 1+10*δ := by linarith
  have h2 : a ≤ (1+10*δ)*b := by
    linarith only [h, mul_le_mul_of_nonneg_left hl h1, hg, hd']
  have h3 := (div_le_iff₀ hb).mpr h2
  have h4 := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h4
  linarith only [h3,h4]

theorem descent {n : ℕ} {x y z : ℕ → ℝ}
    (hd : 0 ≤ δ) (hxy : x 0 ≤ y 0) (hi : log (y 0) - log (x 0) ≤ 10*δ)
    (hb : ∀ i < n, 1+v ≤ x i) (hp : ∀ i ≤ n, 1 ≤ x i)
    (hx : ∀ i < n, x (i+1)^2 = 2*x i-1-v)
    (hz : ∀ i < n, z i^2 = 2*y i-1-v) (hz' : ∀ i < n, 0 ≤ z i)
    (hy : ∀ i < n, z i ≤ y (i+1)) (hy' : ∀ i < n, y (i+1) ≤ z i + δ) :
    x n ≤ y n ∧ log (y n) - log (x n) ≤ (10+n)*δ := by
  induction n with
  | zero => simpa using And.intro hxy hi
  | succ n ih =>
    obtain ⟨h1,h2⟩ := ih (fun i h => hb i (by omega)) (fun i h => hp i (by omega))
      (fun i h => hx i (by omega)) (fun i h => hz i (by omega))
      (fun i h => hz' i (by omega)) (fun i h => hy i (by omega)) (fun i h => hy' i (by omega))
    obtain ⟨h3,h4⟩ := GridLog.step (hb n (by omega)) h1 (by linarith [hp n (by omega)])
      (hx n (by omega)) (hz n (by omega)) (hp (n+1) le_rfl) (hz' n (by omega))
      (hy n (by omega)) (hy' n (by omega)) hd
    refine ⟨h3,?_⟩
    push_cast
    linarith only [h2,h4]

#print axioms small
#print axioms initial
#print axioms descent
end
end Periodic.GridHeight
