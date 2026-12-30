import Setup

namespace Periodic.Bulk
noncomputable section
open Setup
variable {ι : Type*}

structure Jet (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k j : ℕ) where
  W : ℝ → ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  cell : Local.Cell W P Q
  val : ∀ t ∈ Set.Icc (0:ℝ) 1, W t = prof s a l b k ((j:ℝ)+t)
  left : P 0 = DA s a l b k j
  right : P 1 = DA s a l b k ((j:ℝ)+1)
  bound : ∀ t ∈ Set.Ioo (0:ℝ) 1, |Q t| ≤ 512*T s a l b k j
  vel : |v s a l b k j| ≤ 1/16384
  square : A s a l b k j * (v s a l b k j)^2 ≤ 512*T s a l b k j
  small : 512*T s a l b k j ≤ A s a l b k j / 131072
end
end Periodic.Bulk
