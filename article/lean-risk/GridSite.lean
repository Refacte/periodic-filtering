import GridHeight
import GridRoot
import EscapeCut
namespace Periodic.GridSite
noncomputable section
open Real EscapeExp EscapeCut
set_option maxHeartbeats 1200000
variable {H D V Y n : ℕ} {u b : ℝ}

def reverse (H V Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | j+1 => GridRoot.step H V (reverse H V Y j)

theorem seed (hu : (D:ℝ) ≤ u) (hd : 7 ≤ D) (hp : 0 < b)
    (hl : 2*exp u - 2 ≤ b) (hr : b ≤ 2*exp u) :
    b ≤ (threshold u D D:ℝ)/2^D ∧
    log ((threshold u D D:ℝ)/2^D) - log b ≤ 10*mesh D := by
  obtain ⟨a,c⟩ := guard (by linarith : 0 ≤ u) (le_refl D)
  have h := hr.trans a
  refine ⟨h,GridHeight.initial (hp.trans_le h) hp ?_ hl (mesh_bounds D).1.le ?_ ?_⟩
  · linarith only [c]
  · rw [mul_comm]
    exact ample hu
  · linarith only [mesh_small hd]

theorem chain {x : ℕ → ℝ} (hH : 0 < H)
    (hxy : x 0 ≤ (Y:ℝ)/H) (hi : log ((Y:ℝ)/H) - log (x 0) ≤ 10*(1/(H:ℝ)))
    (hb : ∀ i < n, 1+(V:ℝ)/H ≤ x i) (hp : ∀ i ≤ n, 1 ≤ x i)
    (hx : ∀ i < n, x (i+1)^2 = 2*x i-1-(V:ℝ)/H) :
    x n ≤ (reverse H V Y n:ℝ)/H ∧
    log ((reverse H V Y n:ℝ)/H) - log (x n) ≤ (10+n)*(1/(H:ℝ)) := by
  induction n with
  | zero => simpa [reverse] using And.intro hxy hi
  | succ n ih =>
    obtain ⟨f,g⟩ := ih (fun i h => hb i (by omega)) (fun i h => hp i (by omega))
      (fun i h => hx i (by omega))
    obtain ⟨a,c⟩ := GridRoot.propagate hH (hb n (by omega)) (hp (n+1) le_rfl) (hx n (by omega)) f
    rw [reverse]
    refine ⟨a,?_⟩
    push_cast
    linarith only [g,c]

theorem endpoint {x : ℕ → ℝ} (hu : (D:ℝ) ≤ u) (hd : 7 ≤ D)
    (hl : 2*exp u - 2 ≤ x 0) (hr : x 0 ≤ 2*exp u)
    (hb : ∀ i < n, 1+(V:ℝ)/2^D ≤ x i) (hp : ∀ i ≤ n, 1 ≤ x i)
    (hx : ∀ i < n, x (i+1)^2 = 2*x i-1-(V:ℝ)/2^D)
    (hw : x n ≤ 2) (he : (10+n)*mesh D ≤ 1/2) :
    let y := (reverse (2^D) V (threshold u D D) n:ℝ)/2^D
    x n ≤ y ∧ y-x n ≤ 4*((10+n)*mesh D) := by
  have h0 : 0 < x 0 := by linarith [hp 0 (by omega)]
  have hs := seed hu hd h0 hl hr
  have h := chain (x := x) (H := 2^D) (V := V) (Y := threshold u D D) (n := n)
  push_cast at h
  obtain ⟨a,c⟩ := h (by positivity) hs.1 hs.2 hb hp hx
  have h1 : 0 < x n := by linarith [hp n le_rfl]
  exact ⟨a,GridHeight.small (h1.trans_le a) h1 hw c (by unfold mesh; positivity) he⟩

#print axioms seed
#print axioms chain
#print axioms endpoint
end
end Periodic.GridSite
