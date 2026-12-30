import SparseReturn
import Mathlib.Analysis.Convex.Jensen
namespace Periodic.SparsePass
open Finset
noncomputable section
set_option maxHeartbeats 3000000
variable {d : ℕ} {R ε η : ℝ}

def clip (R v : ℝ) := max (-R) (min R v)

def dot (r y : Fin d → ℝ) := ∑ i, r i * y i

def dist (y z : Fin d → ℝ) := ∑ i, (y i-z i)^2

def mean (n : ℕ) (x : ℕ → ℝ) := (∑ t ∈ range n, x t) / n

def avg (n : ℕ) (y : ℕ → Fin d → ℝ) : Fin d → ℝ :=
  fun i => mean n (fun t => y t i)

def mass (r : Fin d → ℝ) := ∑ i, |r i|

def face (R : ℝ) (r : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if 0 ≤ r i then -R else R

theorem face_box (h : 0 ≤ R) (r : Fin d → ℝ) (i : Fin d) :
    |face R r i| ≤ R := by
  unfold face
  split <;> simp [abs_of_nonneg h]

theorem opposite (R : ℝ) (r : Fin d → ℝ) :
    dot r (face R r) = -R * mass r := by
  unfold dot mass face
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  split
  · next h => rw [abs_of_nonneg h]; ring
  · next h => rw [abs_of_neg (lt_of_not_ge h)]; ring

theorem perturbed {y z r g w : ℝ}
    (he : 0 ≤ η) (hy : |y| ≤ R) (hz : |z| ≤ R)
    (hg : |g| ≤ 2) (err : |r - g| ≤ ε) (hw : w = clip R (y-η*g)) :
    2*η*(r*y - r*z) ≤ (y-z)^2 - (w-z)^2 + 4*η^2 + 4*η*R*ε := by
  have h := SparseReturn.step (η:=η) (y:=y) (abs_le.mp hz) hg
  have b : |y-z| ≤ 2*R := by linarith [abs_sub y z]
  have q := mul_le_mul err b (abs_nonneg _) ((abs_nonneg _).trans err)
  rw [← abs_mul] at q
  rw [hw, clip]
  linarith only [h, mul_le_mul_of_nonneg_left ((le_abs_self _).trans q) he]

structure Run (n : ℕ) (R η ε : ℝ) (y r g : ℕ → Fin d → ℝ) : Prop where
  init : ∀ i, y 0 i = 0
  bound : ∀ t < n, ∀ i, |g t i| ≤ 2
  error : ∀ t < n, ∀ i, |r t i - g t i| ≤ ε
  update : ∀ t < n, ∀ i, y (t+1) i = clip R (y t i - η*g t i)

variable {n : ℕ} {y r g : ℕ → Fin d → ℝ}

theorem feasible (run : Run n R η ε y r g) (hr : 0 ≤ R) (t : ℕ) (ht : t ≤ n)
    (i : Fin d) : |y t i| ≤ R := by
  cases t with
  | zero => simpa [run.init] using hr
  | succ t =>
    rw [run.update t ht i, clip, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem batch (run : Run n R η ε y r g) (hr : 0 ≤ R) (he : 0 ≤ η)
    {z : Fin d → ℝ} (hz : ∀ i, |z i| ≤ R) (t : ℕ) (ht : t < n) :
    2*η*(dot (r t) (y t) - dot (r t) z) ≤
    dist (y t) z - dist (y (t+1)) z + d*(4*η^2+4*η*R*ε) := by
  unfold dot dist
  rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
  have c : (d:ℝ)*(4*η^2+4*η*R*ε) = ∑ _i : Fin d, (4*η^2+4*η*R*ε) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [c, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← add_assoc]
  exact perturbed he (feasible run hr t ht.le i) (hz i) (run.bound t ht i)
    (run.error t ht i) (run.update t ht i)

theorem accumulated (run : Run n R η ε y r g) (hr : 0 ≤ R) (he : 0 ≤ η)
    {z : Fin d → ℝ} (hz : ∀ i, |z i| ≤ R) :
    2*η*∑ t ∈ range n, (dot (r t) (y t) - dot (r t) z) ≤
    d*R^2+n*(d*(4*η^2+4*η*R*ε)) := by
  have p := sum_le_sum (s := range n) fun t h =>
    batch run hr he hz t (mem_range.mp h)
  rw [← mul_sum, sum_add_distrib, sum_range_sub' (fun t => dist (y t) z),
      sum_const,card_range,nsmul_eq_mul] at p
  have b : dist (y 0) z ≤ d*R^2 := by
    calc
      _ ≤ ∑ _i : Fin d, R^2 := by
        refine sum_le_sum fun i _ => ?_
        rw [run.init,zero_sub,neg_sq,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz i) 2
      _ = _ := by simp
  have h : 0 ≤ dist (y n) z := sum_nonneg fun _ _ => sq_nonneg _
  exact p.trans (add_le_add_left ((sub_le_self _ h).trans b) _)

theorem jensen {Φ : (Fin d → ℝ) → ℝ} (cv : ConvexOn ℝ Set.univ Φ) (hn : 0 < n)
    (x : ℕ → Fin d → ℝ) :
    Φ (avg n x) ≤ mean n (fun t => Φ (x t)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have p := cv.map_sum_le (p := x) (t := range n) (w := fun _ => (n:ℝ)⁻¹)
    (fun _ _ => by positivity) (by simp [hn'.ne']) (fun _ _ => Set.mem_univ _)
  have q : (∑ t ∈ range n, (n:ℝ)⁻¹ • x t) = avg n x := by
    funext i
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul,← mul_sum,avg,mean,div_eq_mul_inv]
    ring
  rw [q] at p
  simp only [smul_eq_mul,← mul_sum] at p
  rw [mean, div_eq_mul_inv, mul_comm]
  exact p

theorem pairing (r : ℕ → Fin d → ℝ) (z : Fin d → ℝ) (n : ℕ) :
    mean n (fun t => dot (r t) z) = dot (avg n r) z := by
  unfold mean dot avg
  unfold mean
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, div_eq_mul_inv]
  ring

#print axioms face_box
#print axioms opposite
#print axioms perturbed
#print axioms feasible
#print axioms batch
#print axioms accumulated
#print axioms jensen
#print axioms pairing
end
end Periodic.SparsePass
