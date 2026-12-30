import Setup

namespace Periodic.PolyWindow
noncomputable section
open Setup

structure Jet (b : Bool) (k j : ℕ) where
  W : ℝ → ℝ
  D : ℝ → ℝ
  Q : ℝ → ℝ
  cell : Local.Cell W D Q
  values : ∀ t ∈ Set.Icc (0:ℝ) 1, W t = w b k ((j:ℝ)+t)
  left : D 0 = dw b k j
  right : D 1 = dw b k (j+1)
  pos : 0 < wt b k j
  nn : 0 ≤ u b k j
  small : u b k j ≤ α
  slope : |dw b k j| ≤ 4 * wt b k j * u b k j
  zeroth : ∀ t ∈ Set.Icc (0:ℝ) 1, |W t| ≤ wt b k j
  first : ∀ t ∈ Set.Icc (0:ℝ) 1, |D t| ≤ 140 * wt b k j * u b k j
  second : ∀ t ∈ Set.Icc (0:ℝ) 1, |Q t| ≤ 420 * wt b k j * (u b k j)^2

end
end Periodic.PolyWindow
