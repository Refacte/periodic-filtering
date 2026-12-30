import GridSchedule
namespace Periodic.GridRatio
noncomputable section
open InverseIteration GridSize
set_option maxHeartbeats 1200000
variable {J N p r s : ℕ}

def cost (J N : ℕ) := 2048*N^3+256*J
def rate (J N : ℕ) := (J^3 / cost J N).size - 1
def ratio (J N : ℕ) := (cost J N:ℝ)/(J:ℝ)^3
def repeats (J N p : ℕ) := (p+4+rate J N-1)/rate J N

theorem eight (hn : 2 ≤ N) (hj : 32*N ≤ J) : 8*cost J N ≤ J^3 := by
  have h₁ := Nat.pow_le_pow_left hj 3
  have h₂ : 4096*J ≤ J^3 := by
    have h := Nat.mul_le_mul_right J (Nat.pow_le_pow_left (by omega : 64 ≤ J) 2)
    nlinarith only [h]
  unfold cost
  linarith only [h₁,h₂]

theorem three (hn : 2 ≤ N) (hj : 32*N ≤ J) : 3 ≤ rate J N := by
  have h : 0 < cost J N := by
    unfold cost
    have : 0 < J := by omega
    positivity
  have g := (Nat.le_div_iff_mul_le h).mpr (eight hn hj)
  unfold rate
  by_contra! a
  have h' := Nat.size_le.mp (by omega : (J^3 / cost J N).size ≤ 3)
  norm_num at h'
  omega

theorem bound (hn : 2 ≤ N) (hj : 32*N ≤ J) :
    ratio J N ≤ unit (rate J N) := by
  have h₁ := three hn hj
  have h : 2^rate J N ≤ J^3/cost J N := by
    unfold rate at *
    by_contra! g
    have := Nat.size_le.mpr g
    omega
  have hp : 0 < cost J N := by
    unfold cost
    have : 0 < J := by omega
    positivity
  have ht := (Nat.le_div_iff_mul_le hp).mp h
  have hm : (2:ℝ)^rate J N * cost J N ≤ (J:ℝ)^3 := by exact_mod_cast ht
  have hj0 : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  unfold ratio unit
  field_simp
  linarith only [hm]

theorem count (hn : 2 ≤ N) (hj : 32*N ≤ J) : p+4 ≤ rate J N * repeats J N p := by
  have h := three hn hj
  have g := Nat.mod_add_div (p+4+rate J N-1) (rate J N)
  have w := Nat.mod_lt (p+4+rate J N-1) (by omega : 0 < rate J N)
  unfold repeats
  omega

theorem estimates (hn : 2 ≤ N) (hj : 32*N ≤ J) :
    0 ≤ ratio J N ∧ ratio J N ≤ 1/8 ∧ ratio J N ^ repeats J N p ≤ unit p / 16 := by
  have h₀ : 0 ≤ ratio J N := by unfold ratio; positivity
  have h := bound hn hj
  refine ⟨h₀,h.trans ?_,(pow_le_pow_left₀ h₀ h _).trans ?_⟩
  · unfold unit
    have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (three hn hj)
    norm_num at ht
    exact one_div_le_one_div_of_le (by norm_num) ht
  · unfold unit
    rw [div_pow,one_pow,← pow_mul]
    have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (count (p := p) hn hj)
    rw [pow_add] at ht
    norm_num at ht
    field_simp
    linarith only [ht]

#print axioms eight
#print axioms three
#print axioms bound
#print axioms count
#print axioms estimates
end
end Periodic.GridRatio
