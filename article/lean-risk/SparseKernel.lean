import SparseGap
import MomentLens
import Physical
import Local
namespace Periodic.SparseKernel
noncomputable section
open Physical MomentLens SparseGap MeasureTheory
set_option maxHeartbeats 2300000

/-- Integral against +1 outside [l,r] and -1 inside. -/
def signed (K : ℝ → ℝ) (l r : ℝ) :=
  (∫ t in (0:ℝ)..1, K t) - 2*(∫ t in l..r, K t)

theorem minor {K : ℝ → ℝ} (hc : Continuous K) {l r : ℝ}
    (a : 0 ≤ l) (b : l ≤ r) (c : r ≤ 1) :
    signed K l r ≤ ∫ t in (0:ℝ)..1, |K t| := by
  have pieces (x y : ℝ) (h : x ≤ y) :
      |∫ t in x..y, K t| ≤ ∫ t in x..y, |K t| :=
    intervalIntegral.abs_integral_le_integral_abs h
  have h1 := (le_abs_self _).trans (pieces _ _ a)
  have h2 := (neg_le_abs _).trans (pieces _ _ b)
  have h3 := (le_abs_self _).trans (pieces _ _ c)
  have i := hc.intervalIntegrable (μ:=volume)
  have j := hc.abs.intervalIntegrable (μ:=volume)
  unfold signed
  linarith only [h1,h2,h3,
    intervalIntegral.integral_add_adjacent_intervals (i 0 l) (i l r),
    intervalIntegral.integral_add_adjacent_intervals (i 0 r) (i r 1),
    intervalIntegral.integral_add_adjacent_intervals (j 0 l) (j l r),
    intervalIntegral.integral_add_adjacent_intervals (j 0 r) (j r 1)]

theorem affine {f : ℝ → ℝ} (hf : Continuous f) (x y : ℝ) {p q l r : ℝ}
    (a : arc p q l r) :
    signed (kernel f x y) l r =
       signed (kernel f 0 0) l r + (p-1/2)*x+(q-1/2)*y := by
  have c : Continuous (kernel f 0 0) :=
    continuous_iff_continuousAt.mpr fun t => (kernel_deriv hf 0 0 t).continuousAt
  have add (u v : ℝ) :
      (∫ t in u..v, kernel f x y t) = (∫ t in u..v, kernel f 0 0 t) +
          ((v-u)*x+(v^2-u^2)/2*(y-x)) := by
    rw [← Local.line_int,← intervalIntegral.integral_add (c.intervalIntegrable _ _)
        ((Local.line_cont _ _).intervalIntegrable _ _)]
    exact congrArg (fun g : ℝ → ℝ => ∫ t in u..v, g t) (funext (chord f x y))
  unfold signed
  rw [add,add,a.2.2.2.1,a.2.2.2.2]
  ring

theorem cell {f : ℝ → ℝ} (hf : Continuous f) (x y : ℝ) {p q l r : ℝ}
    (a : arc p q l r) :
    signed (kernel f 0 0) l r + (p-1/2)*x + (q-1/2)*y ≤
       ∫ t in (0:ℝ)..1, |kernel f x y t| := by
  rw [← affine hf x y a]
  exact minor (continuous_iff_continuousAt.mpr fun t =>
    (kernel_deriv hf x y t).continuousAt) a.1 a.2.1 a.2.2.1

def base (P : Cells) (l r : Physical.Seq) (j : ℕ) :=
  signed (kernel (P j) 0 0) (l j) (r j)

/-- A sparse sum of computable quantities bounds excess of the physical
    trial over every comparison path with the same endpoint data. -/
theorem certificate {n : ℕ} {P : Cells} {M W p q l r D x y : Physical.Seq} {c : ℝ}
    (cont : ∀ j ≤ n, Continuous (P j))
    (arcs : ∀ j ≤ n, arc (p j) (q j) (l j) (r j))
    (a : D 0 = 0) (b : D (n+1) = 0)
    (balance : ∀ i < n, q i+p (i+1) = 1+2*D (i+1)-D i-D (i+2))
    (box : ∀ i < n, 0 ≤ D (i+1) ∧ D (i+1) ≤ W i)
    (start : x 0 = y 0 ∨ p 0-1/2+D 1+c = 0)
    (last : x (n+1) = y (n+1)) :
    value n M W y (cost P y) c - value n M W x (cost P x) c ≤
    gap n M W (fun i => p i-1/2) (fun i => q i-1/2) D (base P l r) y (cost P y) := by
  apply certify a b _ box _ start last
  · intro i hi
    change q i-1/2+(p (i+1)-1/2) = _
    linarith only [balance i hi]
  exact fun j h => cell (cont j h) _ _ (arcs j h)

#print axioms minor
#print axioms affine
#print axioms cell
#print axioms certificate
end
end Periodic.SparseKernel
