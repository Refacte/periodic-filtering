import RateWidth
import RateBlock
namespace Periodic.RateFloor
noncomputable section
open Real RateWidth RateTransfer
set_option maxHeartbeats 2000000

theorem rounding {B C P c r : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hr : 0 < r)
    (leg : ∀ n : ℕ, 0 < n → r*n ≤ B → c+r*n ≤ P → r*n ≤ C) :
    min B P - (c+r) < C := by
  set q := min B P
  by_cases h : c ≤ q
  · let n := ⌊(q-c)/r⌋₊
    have u : (n:ℝ) ≤ (q-c)/r := Nat.floor_le (div_nonneg (sub_nonneg.mpr h) hr.le)
    have l : (q-c)/r < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have a := (le_div_iff₀ hr).mp u
    have b := (div_lt_iff₀ hr).mp l
    by_cases hn : 0 < n
    · have uq : q ≤ B := min_le_left _ _
      have vq : q ≤ P := min_le_right _ _
      linarith only [b,leg n hn (by linarith only [a,uq,hc]) (by linarith only [a,vq])]
    · have hz := Nat.eq_zero_of_not_pos hn
      rw [hz,Nat.cast_zero] at b
      linarith
  · linarith

variable {B C D M : ℝ}

/-- A geometric block construction at every available block count. -/
def Blocks (M B C D : ℝ) : Prop :=
  ∀ n : ℕ, 2*((n:ℝ)+1) ≤ B →
    ∃ X Y d e, RateBlock.Data M n X Y d e ∧
      ((∀ k ≤ n, D < d k ∧ D < e k) → 2*((n:ℝ)+1) ≤ C)

theorem lower {c : ℝ} (hp : 0 < D) (hu : D ≤ 1/2)
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hM : 4096 ≤ M) (hm : M/4 ≤ (4:ℝ)^c)
    (a : Blocks M B C D) : min B (width D) - (c+2) < C := by
  refine rounding hC hc (by norm_num) ?_
  intro n hn hB hP
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ] at hB ⊢
    obtain ⟨X,Y,d,e,h,w⟩ := a n hB
    apply w
    intro k hk
    have ht := fromLog hp hu hP
    rw [doubleExponent] at ht
    exact RateBlock.high hM h (ht.trans (RateTransfer.mono (neg_le_neg
      (mul_le_mul_of_nonneg_right hm (show 0 ≤ (16:ℝ)^(n+1) by positivity))))) hk

theorem eleven (hp : 0 < D) (hu : D ≤ 1/2) (hC : 0 ≤ C)
    (a : Blocks (2^20) B C D) :
    min B (width D)-11 < C := by
  have hm : ((2:ℝ)^20)/4 ≤ (4:ℝ)^(9:ℝ) := by
    rw [show (9:ℝ) = ↑(9:ℕ) by norm_num,rpow_natCast];norm_num
  simpa only [show (9:ℝ)+2 = 11 by norm_num] using lower hp hu hC (by norm_num) (by norm_num) hm a

theorem seven (hp : 0 < D) (hu : D ≤ 1/2) (hC : 0 ≤ C)
    (a : Blocks (2^12) B C D) :
    min B (width D)-7 < C := by
  have hm : ((2:ℝ)^12)/4 ≤ (4:ℝ)^(5:ℝ) := by
    rw [show (5:ℝ) = ↑(5:ℕ) by norm_num,rpow_natCast];norm_num
  simpa only [show (5:ℝ)+2 = 7 by norm_num] using lower hp hu hC (by norm_num) (by norm_num) hm a

#print axioms rounding
#print axioms lower
#print axioms eleven
#print axioms seven
end
end Periodic.RateFloor
