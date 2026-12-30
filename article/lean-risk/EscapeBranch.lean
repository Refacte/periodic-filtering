import EscapeSolve
import EscapeRegister
namespace Periodic.EscapeBranch
noncomputable section
open Periodic.EscapeScaleGrid Periodic.EscapeSolve Periodic.EscapeLimit
set_option maxHeartbeats 1000000
variable {s D b k : ℕ} {T : ℝ}

def Horizon (T : ℝ) (D s : ℕ) : Prop :=
  0 < s ∧ (D:ℝ) ≤ 2^s*T ∧ ∀ j : ℕ, 0 < j → j < s → 2^j*T < D

theorem exists_horizon (hT : 0 < T) (D : ℕ) : ∃ s, Horizon T D s := by
  let p (j : ℕ) := 0 < j ∧ (D:ℝ) ≤ 2^j*T
  have he : ∃ j, p j := by
    obtain ⟨j,hj⟩ := exists_nat_gt ((D:ℝ)/T)
    have hu : (j:ℝ) ≤ 2^(j+1) := by
      exact_mod_cast (show j ≤ 2^(j+1) by have := Nat.lt_two_pow_self (n := j+1); omega)
    exact ⟨j+1, Nat.succ_pos _, (div_le_iff₀ hT).mp (hj.le.trans hu)⟩
  have hs := Nat.find_spec he
  exact ⟨Nat.find he, hs.1, hs.2, fun j hj hjs =>
    lt_of_not_ge fun h => Nat.find_min he hjs ⟨hj,h⟩⟩

theorem regular (h : Horizon T D s) (hsmall : 2*T < D) :
    1 < s ∧ 2^s*T < 2*D := by
  have hn : 1 < s := by
    by_contra! he
    have ho : s = 1 := le_antisymm he h.1
    have ha := h.2.1
    rw [ho,pow_one] at ha
    exact hsmall.not_ge ha
  have hp := h.2.2 (s-1) (by omega) (by omega)
  refine ⟨hn,?_⟩
  have he : (2:ℝ)^s = 2^(s-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel h.1]
  rw [he]
  linarith

theorem tiny (hT : 0 < T) (h : 2^s*T < 2*D) (hs : D.size+2 < s) :
    ⌈2*T⌉₊ = 1 := by
  have hd : (D:ℝ) < 2^D.size := by exact_mod_cast Nat.lt_size_self D
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hs.le
  rw [pow_add] at he
  have ht : 2*T ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^D.size)).mp
    linarith [mul_le_mul_of_nonneg_right he hT.le]
  have hl : 0 < ⌈2*T⌉₊ := Nat.ceil_pos.mpr (by positivity)
  exact le_antisymm (Nat.ceil_le.mpr (by simpa using ht)) hl

/-- The implementation substitutes 1 for the ceiling in the small-target regime. -/
def programmedHead (T : ℝ) (D s : ℕ) :=
  2+2*(if s ≤ D.size+2 then ⌈2*T⌉₊ else 1)

theorem head_eq (hT : 0 < T) (h : Horizon T D s) (hsmall : 2*T < D) :
    programmedHead T D s = head T := by
  unfold programmedHead head
  split
  · rfl
  · rename_i he
    rw [tiny hT (regular h hsmall).2 (lt_of_not_ge he)]

theorem branch (hT : 0 < T) (h : Horizon T (b+16) s) (hsmall : 2*T < (b:ℝ)+16)
    (hk : 0 < k) (τ : ℕ) :
    let D := b+16
    let P := precision D s
    let r := EscapeBisect.output (oracle T D s k τ) (P+programmedHead T D s)
      (EscapeExp.mesh P) (EscapeExp.mesh D)
    ∃! W, 0 < W ∧ G W = T ∧ 0 < r.1 ∧ r.1 ≤ W ∧ W ≤ r.2 ∧ r.2/r.1 ≤ 1+1/(2:ℝ)^b := by
  have hs : 2*T < ((b+16:ℕ):ℝ) := by push_cast; exact hsmall
  dsimp only
  rw [head_eq hT h hs]
  exact EscapeSolve.inverse (b := b) hk h.1 hT (by simpa using h.2.1) τ

#print axioms exists_horizon
#print axioms regular
#print axioms tiny
#print axioms head_eq
#print axioms branch
end
end Periodic.EscapeBranch
