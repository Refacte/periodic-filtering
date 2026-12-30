import EscapeGrid
import EscapeOrdinary
import EscapeLoop
namespace Periodic.EscapeMachine
noncomputable section
open Periodic.EscapeOrbit Periodic.EscapeRound Periodic.EscapeGrid
set_option maxHeartbeats 1000000
variable {M V s k i : ℕ} {X : ℤ}

/-- Integer coordinate of the interpolated block after the guard subtraction. -/
def hop (X : ℤ) (V M s k : ℕ) : ℤ :=
  let R := radius X V M
  let m := depth R k
  EscapeJump.units M m (span s k R M) (EscapeLoop.samples X V M m) - 1

/-- A threshold of one selects accelerated mode. A larger threshold allows
ordinary steps for short blocks. Any threshold at least s forces direct mode. -/
def stride (X : ℤ) (V M s k τ : ℕ) : ℕ :=
  let j := span s k (radius X V M) M
  if j ≤ τ then 1 else j

def move (X : ℤ) (V M s k τ : ℕ) : ℤ :=
  if span s k (radius X V M) M ≤ τ then EscapeOrdinary.step X V M else hop X V M s k

def height (X : ℤ) (M : ℕ) : ℝ := (X:ℝ)/M + 1

theorem distance (X : ℤ) (V M k τ : ℕ) (hs : 0 < s) :
    0 < stride X V M s k τ ∧ stride X V M s k τ ≤ s := by
  unfold stride
  dsimp only
  split
  · exact ⟨by decide,hs⟩
  · exact ⟨by omega,min_le_left _ _⟩

theorem hop_value (X : ℤ) (V s k : ℕ) (hM : 0 < M) :
    height (hop X V M s k) M = EscapeGrid.result X V M s k := by
  let R := radius X V M
  let m := depth R k
  let j := span s k R M
  have hm : (0:ℤ) < M := by exact_mod_cast hM
  have hx : (X:ℝ) = ((M:ℤ):ℝ)*((X:ℝ)/M) := by push_cast; field_simp
  have hv : ((V:ℤ):ℝ) = ((M:ℤ):ℝ)*((V:ℝ)/M) := by push_cast; field_simp
  have e := EscapeJump.exact_output hm hx hv (EscapeLoop.input_table X V M m) j
  unfold EscapeJump.output at e
  push_cast at e
  unfold EscapeGrid.result
  change _ = jump (1/(M:ℝ)) ((V:ℝ)/M) ((X:ℝ)/M) j m
  rw [← e]
  change ((EscapeJump.units M m j (EscapeLoop.samples X V M m)-1:ℤ):ℝ)/M + 1 = _
  push_cast
  field_simp
  ring

theorem mixed (X : ℤ) (V s τ : ℕ) (hk : 0 < k) (hM : 0 < M) :
    (f ((V:ℝ)/M))^[stride X V M s k τ] (height X M)-3*(1/M) ≤
      height (move X V M s k τ) M ∧
    height (move X V M s k τ) M ≤ (f ((V:ℝ)/M))^[stride X V M s k τ] (height X M) := by
  unfold stride move
  dsimp only
  split
  · obtain ⟨a,b⟩ := EscapeOrdinary.step_bound X V hM
    refine ⟨?_,b⟩
    change f _ ((X:ℝ)/M+1) - 3*(1/(M:ℝ)) ≤ (EscapeOrdinary.step X V M:ℝ)/M + 1
    linarith [show 0 ≤ 1/(M:ℝ) by positivity]
  · rw [hop_value X V s k hM]
    exact EscapeGrid.block X V s hk hM

theorem invariant (hM : 0 < M) (hV : 6 ≤ V) (hk : 0 < k) (hs : 0 < s) (τ : ℕ)
    (ha : yval ((V:ℝ)/M-6*(1/M)) i ≤ height X M)
    (hb : height X M ≤ yval ((V:ℝ)/M) i) :
    yval ((V:ℝ)/M-6*(1/M)) (i+stride X V M s k τ) ≤ height (move X V M s k τ) M ∧
    height (move X V M s k τ) M ≤ yval ((V:ℝ)/M) (i+stride X V M s k τ) := by
  have hv : 6*(1/(M:ℝ)) ≤ (V:ℝ)/M := by
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hV) (by positivity)
  obtain ⟨a,b⟩ := mixed X V s τ hk hM
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (distance X V M k τ hs).1.ne'
  rw [hl] at a b ⊢
  exact EscapeShadow.block hv (by positivity) ha hb a b

#print axioms distance
#print axioms hop_value
#print axioms mixed
#print axioms invariant
end
end Periodic.EscapeMachine
