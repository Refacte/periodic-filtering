import UniCell
namespace Periodic.FaceCell
noncomputable section
open Grid Physical Frame UniCell KernelLimit Set
set_option maxHeartbeats 1800000
variable {p : ℝ → ℝ} {x y z : Path} {l n : ℕ}

def loss (p : ℝ → ℝ) (x : Path) (i : ℕ) :=
  Link.integral p i (x i) (x (i+1))

def row (p : ℝ → ℝ) (x : Path) (i : ℕ) :=
  B (cells p) x (i-1) + A (cells p) x i

def tapAt (p : ℝ → ℝ) (x : Path) (i : ℕ) :=
  Moments.weights (Hat.hat p) x i

theorem scalar (a b : ℝ) : (b-a)*sg a ≤ |b|-|a| := by
  unfold sg
  split
  · rename_i h
    rw [abs_of_neg h]
    linarith only [neg_le_abs b]
  · rename_i h
    rw [abs_of_nonneg (not_lt.mp h)]
    linarith only [le_abs_self b]

theorem tangent (hp : Regular p) (x y : Path) (i : ℕ) :
    (y i-x i)*A (cells p) x i + (y (i+1)-x (i+1))*B (cells p) x i ≤
    loss p y i - loss p x i := by
  let g := val p i x
  let k := val p i y
  have hl := ShapeInt.integrable (cval hp i x)
    (show Continuous (fun t : ℝ => 1-t) by fun_prop) 0 1
  have hr := ShapeInt.integrable (cval hp i x) continuous_id' 0 1
  change (y i-x i)*(∫ t in (0:ℝ)..1, (1-t)*sg (g t)) +
    (y (i+1)-x (i+1))*(∫ t in (0:ℝ)..1, t*sg (g t)) ≤
    (∫ t in (0:ℝ)..1, |k t|) - (∫ t in (0:ℝ)..1, |g t|)
  have hk := (cval hp i y).abs.intervalIntegrable (μ := MeasureTheory.volume) (0:ℝ) 1
  have hg := (cval hp i x).abs.intervalIntegrable (μ := MeasureTheory.volume) (0:ℝ) 1
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_add (hl.const_mul _) (hr.const_mul _),
    ← intervalIntegral.integral_sub hk hg]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hl.const_mul _).add (hr.const_mul _)) (hk.sub hg)
  intro t _
  apply le_trans _ (scalar (g t) (k t))
  apply le_of_eq
  unfold g k val kernel
  ring

#print axioms scalar
#print axioms tangent
end
end Periodic.FaceCell
