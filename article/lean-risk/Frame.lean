import Theory

namespace Periodic.Frame
noncomputable section
open Grid Physical

def sg (x : ℝ) : ℝ := if x < 0 then -1 else 1
def left (p : ℝ → ℝ) (x y : ℝ) := L (fun t => sg (Physical.kernel p x y t))
def right (p : ℝ → ℝ) (x y : ℝ) := R (fun t => sg (Physical.kernel p x y t))

structure Laws (p : ℝ → ℝ) (x y : ℝ) : Prop where
  lb : -1/2 ≤ left p x y ∧ left p x y ≤ 1/2
  rb : -1/2 ≤ right p x y ∧ right p x y ≤ 1/2
  posL : 0 < x → -1/2 < left p x y
  posR : 0 < y → -1/2 < right p x y
  neg : x ≤ 0 → y ≤ 0 → left p x y = -1/2 ∧ right p x y = -1/2
  forward : 0 ≤ x → L p + x - y ≤ 0 → 0 < y ∧ right p x y = 1/2
  backward : 0 ≤ y → R p + y - x ≤ 0 → 0 < x ∧ left p x y = 1/2
  lr : 0 < x → y < 0 → ∃ a ∈ Set.Ioo (0:ℝ) 1,
    left p x y = 1/2 - (1-a)^2 ∧ right p x y = -1/2 + a^2
  rl : x < 0 → 0 < y → ∃ b ∈ Set.Ioo (0:ℝ) 1,
    left p x y = -1/2 + b^2 ∧ right p x y = 1/2 - (1-b)^2
  positiveL : 0 < L p
  positiveR : 0 < R p

def smooth (P : Cells) (N : ℕ) (x : Path) :=
  ∑ i ∈ Finset.range N, Physical.cost P x i
def tap (P : Cells) (N : ℕ) (x : Path) (i : ℕ) :=
  (if i < N then L (P i) + x i - x (i+1) else 0) +
  (if 0 < i then R (P (i-1)) + x i - x (i-1) else 0)
def J (P : Cells) (N : ℕ) (D : ℝ) (x : Path) :=
  smooth P N x + D*(∑ i ∈ Finset.range (N+1), Risk.loss (tap P N x i))

def A (P : Cells) (x : Path) (i : ℕ) := left (P i) (x i) (x (i+1))
def B (P : Cells) (x : Path) (i : ℕ) := right (P i) (x i) (x (i+1))

structure Stationary (P : Cells) (N : ℕ) (D : ℝ) (x z : Path) : Prop where
  ends : Quartic.admits N x
  box : ∀ i ≤ N, -D ≤ z i ∧ z i ≤ 0
  active : ∀ i ≤ N, tap P N x i * z i = D * Risk.loss (tap P N x i)
  balance : ∀ i, 0 < i → i < N →
    z (i-1) + z (i+1) - 2*z i = B P x (i-1) + A P x i

end
end Periodic.Frame
