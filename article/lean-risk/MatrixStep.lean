import Frame

namespace Periodic.MatrixStep
noncomputable section
open Finset Grid Frame
set_option maxHeartbeats 1500000

/-- Variation with the prescribed endpoint heights fixed. -/
def dir (N : ℕ) (u : Path) (i : ℕ) : ℝ :=
  if 0 < i ∧ i < N then u (i-1) else 0

/-- The tap-by-height matrix. Columns start at the first interior knot. -/
def T (i j : ℕ) : ℝ :=
  (if i=j+1 then 2 else 0) - (if i=j then 1 else 0) - (if i=j+2 then 1 else 0)

theorem component (N i : ℕ) (u : Path) :
    (∑ j ∈ range (N-1), if i=j+1 then u j else 0) = dir N u i := by
  cases i with
  | zero => simp [dir]
  | succ i =>
    simp [dir,show i < N-1 ↔ i+1 < N by omega]

theorem row (N i : ℕ) (u : Path) :
    (∑ j ∈ range (N-1), T i j * u j) =
      2*dir N u i - dir N u (i+1) - dir N u (i-1) := by
  rw [← component, ← component, ← component,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  have e : i-1=j+1 ↔ i=j+2 := by omega
  simp only [T,e,Nat.add_right_cancel_iff,sub_mul,ite_mul,mul_ite,zero_mul,mul_zero,one_mul]

theorem action {P : Physical.Cells} {N i : ℕ} (hi : i ≤ N) (x u : Path) (t : ℝ) :
    tap P N (fun j => x j + t*dir N u j) i = tap P N x i +
      t * (∑ j ∈ range (N-1), T i j * u j) := by
  rw [row]
  unfold tap
  by_cases hp : 0 < i
  · by_cases hn : i < N
    · simp only [if_pos hp,if_pos hn]
      ring
    · have hz : dir N u i = 0 := if_neg (by omega)
      have hz' : dir N u (i+1) = 0 := if_neg (by omega)
      simp only [if_pos hp,if_neg hn,hz,hz']
      ring
  · have hz : dir N u i = 0 := if_neg (by omega)
    have hz' : dir N u (i-1) = 0 := if_neg (by omega)
    by_cases hn : i < N
    · simp only [if_neg hp,if_pos hn,hz,hz']
      ring
    · have hz'' : dir N u (i+1) = 0 := if_neg (by omega)
      simp only [if_neg hp,if_neg hn,hz,hz',hz'']
      ring

theorem transpose {N j : ℕ} (hj : j < N-1) (z : Path) :
    (∑ i ∈ range (N+1), z i * T i j) = 2*z (j+1) - z j - z (j+2) := by
  have a : j < N+1 := by omega
  have b : j+1 < N+1 := by omega
  have c : j+2 < N+1 := by omega
  simp [T,mul_sub,mul_ite,sum_sub_distrib,a,b,c,mul_comm]

theorem firstVariation {N : ℕ} (a b u : Path) :
    (∑ i ∈ range N, (a i * dir N u i + b i * dir N u (i+1))) =
      ∑ j ∈ range (N-1), (b j + a (j+1))*u j := by
  cases N with
  | zero => simp
  | succ n =>
    let f (i : ℕ) := a i * dir (n+1) u i
    let g (i : ℕ) := b i * dir (n+1) u (i+1)
    have hf : f 0 = 0 := by simp [f,dir]
    have hg : g n = 0 := by simp [g,dir]
    change (∑ i ∈ range (n+1), (f i + g i)) = _
    rw [sum_add_distrib,sum_range_succ' f,sum_range_succ g,hf,hg,add_zero,add_zero,
      ← sum_add_distrib,Nat.add_sub_cancel]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    simp [f,g,dir,h,add_mul,add_comm]

#print axioms component
#print axioms row
#print axioms action
#print axioms transpose
#print axioms firstVariation
end
end Periodic.MatrixStep
