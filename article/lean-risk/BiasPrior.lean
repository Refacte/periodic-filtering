import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
namespace Periodic.BiasPrior
open Finset
noncomputable section
set_option maxHeartbeats 1700000
variable {n : ℕ} {p q t : ℝ} {a b c : ℕ → ℝ}

/-- There are n+1 states 0,...,n and n+2 observations 0,...,n+1.
An unrestricted correction c corresponds to the estimate y - c y. -/
def risk (p q : ℝ) (c : ℕ → ℝ) (j : ℕ) := q*(c j)^2 + p*(1-c (j+1))^2

def avg (n : ℕ) (a g : ℕ → ℝ) := ∑ j ∈ range (n+1), a j * g j

def law (n : ℕ) (a : ℕ → ℝ) :=
  (∀ j ≤ n, 0 ≤ a j) ∧ ∑ j ∈ range (n+1), a j = 1

def balance (n : ℕ) (p q : ℝ) (a b : ℕ → ℝ) :=
  ∀ j < n, a (j+1)*q*b (j+1) = a j*p*(1-b (j+1))

def inside (n : ℕ) (b : ℕ → ℝ) :=
  ∀ j < n, 0 < b (j+1) ∧ b (j+1) < 1

def weights (p q : ℝ) (b : ℕ → ℝ) (j : ℕ) :=
  ∏ i ∈ range j, (p*(1-b (i+1))) / (q*b (i+1))

theorem normalized (hp : 0 < p) (hq : 0 < q) (hi : inside n b) :
    ∃ a, law n a ∧ (∀ j ≤ n, 0 < a j) ∧ balance n p q a b := by
  let w := weights p q b
  let s := ∑ j ∈ range (n+1), w j
  have hw : ∀ j ≤ n, 0 < w j := by
    intro j hj
    apply prod_pos
    intro i hi'
    obtain ⟨hl,hr⟩ := hi i ((mem_range.mp hi').trans_le hj)
    exact div_pos (mul_pos hp (sub_pos.mpr hr)) (mul_pos hq hl)
  have hs : 0 < s := sum_pos (fun j hj => hw j (Nat.le_of_lt_succ (mem_range.mp hj)))
    ⟨0,mem_range.mpr (Nat.zero_lt_succ n)⟩
  refine ⟨fun j => w j * s⁻¹, ⟨fun j hj => (mul_pos (hw j hj) (inv_pos.mpr hs)).le, ?_⟩,
    fun j hj => mul_pos (hw j hj) (inv_pos.mpr hs), ?_⟩
  · rw [← sum_mul]
    exact mul_inv_cancel₀ hs.ne'
  · intro j hj
    have hb := (hi j hj).1
    have hw' : w (j+1) = w j * ((p*(1-b (j+1))) / (q*b (j+1))) := prod_range_succ _ _
    dsimp only
    rw [hw']
    field_simp

theorem average_equal (ha : law n a) {g : ℕ → ℝ} (h : ∀ j ≤ n, g j = t) :
    avg n a g = t := by
  unfold avg
  calc
    _ = ∑ j ∈ range (n+1), a j * t :=
      sum_congr rfl (fun j hj => by rw [h j (Nat.le_of_lt_succ (mem_range.mp hj))])
    _ = t := by rw [← sum_mul, ha.2, one_mul]

theorem average_le (ha : law n a) {g : ℕ → ℝ} (h : ∀ j ≤ n, g j ≤ t) :
    avg n a g ≤ t := by
  have he := average_equal (g:=fun _ => t) ha (fun _ _ => rfl)
  apply le_trans _ he.le
  apply sum_le_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  exact mul_le_mul_of_nonneg_left (h j hj') (ha.1 j hj')

theorem cancel (h0 : b 0 = 0) (hn : b (n+1) = 1) (h : balance n p q a b)
    (d : ℕ → ℝ) :
    (∑ j ∈ range (n+1), a j*q*b j*d j) =
    (∑ j ∈ range (n+1), a j*p*(1-b (j+1))*d (j+1)) := by
  rw [sum_range_succ',sum_range_succ (fun j => a j*p*(1-b (j+1))*d (j+1))]
  simp only [h0,hn,mul_zero,zero_mul,sub_self,add_zero]
  exact sum_congr rfl (fun j hj => by rw [h j (mem_range.mp hj)])

def gap (p q : ℝ) (b c : ℕ → ℝ) (j : ℕ) :=
  q*(c j-b j)^2 + p*(c (j+1)-b (j+1))^2

theorem excess (h0 : b 0 = 0) (hn : b (n+1) = 1) (h : balance n p q a b)
    (c : ℕ → ℝ) :
    avg n a (risk p q c) = avg n a (risk p q b) + avg n a (gap p q b c) := by
  let d := fun j => c j-b j
  have hc := cancel h0 hn h d
  unfold avg
  calc
    _ = (∑ j ∈ range (n+1), a j * risk p q b j) +
        (∑ j ∈ range (n+1), a j * gap p q b c j) +
        2*((∑ j ∈ range (n+1), a j*q*b j*d j) -
          (∑ j ∈ range (n+1), a j*p*(1-b (j+1))*d (j+1))) := by
      rw [← sum_sub_distrib,mul_sum,← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      unfold risk gap d
      ring
    _ = _ := by rw [hc, sub_self, mul_zero, add_zero]

#print axioms normalized
#print axioms average_equal
#print axioms average_le
#print axioms cancel
#print axioms excess
end
end Periodic.BiasPrior
