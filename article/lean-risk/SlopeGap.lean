import Reversal

namespace Periodic.SlopeGap
noncomputable section
open Horizon Grid Set Filter Finset
open scoped Topology
set_option maxHeartbeats 1400000
variable {p : ℝ → ℝ} {N : ℕ} {d D P A ε γ : ℝ} {x : Path}
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

/-- Stationarity at the larger width alone controls the secant from below. -/
theorem finite (hp : Density p) (hD : 0 ≤ D) (hd : D < d) (hn : 4 ≤ N)
    (force : ∀ x z, Frame.Stationary (Physical.cells p) N d x z →
      Frame.tap (Physical.cells p) N x 2 ≤ -(P/4)) :
    (d-D)*(P/4) ≤ FiniteDual.optimum p N d - FiniteDual.optimum p N D := by
  have hN : 1 ≤ N := by omega
  have hc := FiniteDual.continuous_cells hp.cont N
  have hq : ∀ t ∈ Ioo (0:ℝ) N, 0 < p t := fun t ht => hp.pos t ht.1
  obtain ⟨y,_,hy,_,_,_,_,h⟩ := FiniteDual.strong hN hp.cont hq (hD.trans hd.le)
  obtain ⟨_,_,g,_,m⟩ := h d (min_le_left _ _) le_rfl
  obtain ⟨z,hz⟩ := KKT.pair (hD.trans hd.le) hc (Cutoff.positive hq) hy m
  have hs : P/4 ≤ ∑ i ∈ range (N+1), Risk.loss (Frame.tap (Physical.cells p) N y i) := by
    apply le_trans _ (Finset.single_le_sum (f:=fun i => Risk.loss (Frame.tap (Physical.cells p) N y i))
      (fun i _ => (Risk.loss_bounds _).1) (show 2 ∈ range (N+1) from mem_range.mpr (by omega)))
    exact le_trans (by linarith [force y z hz]) (le_max_left _ _)
  have hu := GapTransfer.upper hp hD hN hy
  have e : FiniteDual.optimum p N d = Frame.J (Physical.cells p) N d y := g.csSup_eq
  rw [e]
  unfold Frame.J at hu ⊢
  linarith only [hu,mul_le_mul_of_nonneg_left hs (sub_pos.mpr hd).le]

/-- Any eventual uniform tap separation transfers without a loss in
the constant. -/
theorem eventually (hp : Density p) (hD : 0 ≤ D) (hd : D < d)
    (force : ∀ᶠ N : ℕ in atTop, ∀ x z, Frame.Stationary (Physical.cells p) N d x z →
      Frame.tap (Physical.cells p) N x 2 ≤ -(P/4)) :
    (d-D)*(P/4) ≤ value p d - value p D := by
  apply ge_of_tendsto ((RecordLimit.converges hp (hD.trans hd.le)).sub
    (RecordLimit.converges hp hD))
  filter_upwards [force,eventually_ge_atTop 4] with n hf hn
  exact finite hp hD hd hn hf

def separates (p : ℝ → ℝ) (d P : ℝ) :=
  ∀ N ≥ 4, ∀ x z, Frame.Stationary (Physical.cells p) N d x z →
    Frame.tap (Physical.cells p) N x 2 ≤ -(P/4)

theorem limit (hp : Density p) (hD : 0 ≤ D) (hd : D < d) (force : separates p d P) :
    (d-D)*(P/4) ≤ value p d - value p D :=
  eventually hp hD hd ((eventually_ge_atTop 4).mono force)

theorem strict (hp : Density p) (hD : 0 ≤ D) (hd : D < d)
    (hP : 0 < P) (force : separates p d P) : value p D < value p d :=
  sub_pos.mp (lt_of_lt_of_le (mul_pos (sub_pos.mpr hd) (by positivity)) (limit hp hD hd force))

theorem mass (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) (hd : D < d)
    (force : separates (Hat.profile s a l) d P) (hx : Infimum.full x)
    (he : Objective.J (Hat.profile s a l) x D ≤ value (Hat.profile s a l) D + ε) :
    P/4 - ε/(d-D) ≤ GapTransfer.negative (Hat.profile s a l) x := by
  have h := limit (Horizon.bank ha hl hn) hD hd force
  apply le_trans _ (GapTransfer.penalty ha hl hn hD hd hx he)
  rw [sub_le_iff_le_add,← add_div,sub_add_cancel]
  exact (le_div_iff₀ (sub_pos.mpr hd)).mpr (by linarith)

theorem nonlinear (hp : Density p) (hn : (∫ t in Ioi (0:ℝ), p t) = 1)
    (hA : 0 ≤ A) (hd : 2*A < d) (force : separates p d P)
    (hγ : γ < (d-2*A)*(P/4) - ε) :
    ∃ y : Path, (∀ j, 2*A-d ≤ y j ∧ y j ≤ 0) ∧
      ∀ R : Path → ℝ, Reversal.valid p A R (A + value p (2*A) + ε) →
        2*γ < R y - R (-y) :=
  Reversal.reversal hp hn hA hd.le
    (hγ.trans_le (sub_le_sub_right (limit hp (by positivity) hd force) ε))

theorem linear (hp : Density p) (hn : (∫ t in Ioi (0:ℝ), p t) = 1)
    (hA : 0 ≤ A) (hd : 2*A < d) (force : separates p d P)
    {b : Path} (hb : Summable b)
    (he : Reversal.valid p A (Worst.estimate b) (A + value p (2*A) + ε)) :
    P/4 - ε/(d-2*A) ≤ Risk.penalty b := by
  have h := limit hp (by positivity) hd force
  apply le_trans _ (Reversal.negative hp hn hA hd hb he)
  rw [sub_le_iff_le_add,← add_div,sub_add_cancel]
  exact (le_div_iff₀ (sub_pos.mpr hd)).mpr (by linarith)

#print axioms finite
#print axioms eventually
#print axioms limit
#print axioms strict
#print axioms mass
#print axioms nonlinear
#print axioms linear
end
end Periodic.SlopeGap

