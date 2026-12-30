import SpikeForce
import SlopeGap
import Spike

namespace Periodic.HalfLine
noncomputable section
open Grid Set Horizon Spike
set_option maxHeartbeats 2100000
variable {D d A ε V : ℝ} {R : Path → ℝ} {b : Path}

theorem density : Density p := bank coef rates mass

theorem one : (∫ t in Ioi (0:ℝ), p t) = 1 := Balance.one rates mass

theorem separated (hd : d ≤ 0.0000003) : SlopeGap.separates p d P := by
  intro N hn x z g
  apply le_of_lt
  apply SpikeForce.force hn Ppos (FiniteDual.continuous_cells cont N)
    (fun _ _ _ _ => Spike.pos _) _ _ _ hd g
  · intro i hi _ t ht
    apply Spike.upper
    have e : 1 ≤ (i:ℝ) := by exact_mod_cast hi
    linarith [ht.1]
  · intro t ht
    apply Spike.lower
    push_cast
    linarith [ht.2]
  · intro u hu
    have e : Physical.cells p 0 = p := by ext; simp [Physical.cells]
    rw [e]
    exact Spike.start hu

theorem slope (hD : 0 ≤ D) (h : D < d) (hd : d ≤ 0.0000003) :
    (d-D)*(P/4) ≤ value p d - value p D :=
  SlopeGap.limit density hD h (separated hd)

theorem strict (hD : 0 ≤ D) (h : D < d) (hd : d ≤ 0.0000003) :
    value p D < value p d :=
  SlopeGap.strict density hD h Ppos (separated hd)

theorem minimax (hA : 0 ≤ A) :
    IsLeast {v | Radius.bounds Model.signal (target p) A v} (A + value p (2*A)) :=
  Model.optimal density one (fun _ => Growth.finite coef rates) hA

theorem order_cost (hA : 0 ≤ A) (h : 2*A < 0.0000003)
    (hr : Reversal.valid p A R V) (hm : Monotone R) :
    A + value p (2*A) + (0.0000003 - 2*A)*(P/4) ≤ V := by
  have hu := Reversal.monotone density one hA h.le hr hm
  linarith only [hu,slope (by positivity) h le_rfl]

theorem positive_gap : (2.99:ℝ)/10^18 < value p 0.0000003 - value p 0 := by
  have h := slope (D:=0) le_rfl (by norm_num) le_rfl
  apply lt_of_lt_of_le _ h
  norm_num [P]

theorem mass_bound (hA : 0 ≤ A) (h : 2*A < 0.0000003) (hb : Summable b)
    (he : Reversal.valid p A (Worst.estimate b) (A + value p (2*A) + ε)) :
    P/4 - ε/(0.0000003-2*A) ≤ Risk.penalty b :=
  SlopeGap.linear density one hA h (separated le_rfl) hb he

theorem forced (hA : 0 ≤ A) (h : 2*A < 0.0000003) (hb : Summable b)
    (he : Reversal.valid p A (Worst.estimate b) (A + value p (2*A) + ε))
    (hε : ε < (0.0000003-2*A)*(P/4)) :
    ∃ j, b j < 0 :=
  Reversal.forced density one hA h hb he (hε.trans_le (slope (by positivity) h le_rfl))

theorem reversal (hA : 0 ≤ A) (h : 2*A < 0.0000003) {γ : ℝ}
    (hγ : γ < (0.0000003-2*A)*(P/4) - ε) :
    ∃ y : Path, (∀ j, 2*A-0.0000003 ≤ y j ∧ y j ≤ 0) ∧
      ∀ r : Path → ℝ, Reversal.valid p A r (A + value p (2*A) + ε) →
        2*γ < r y - r (-y) :=
  SlopeGap.nonlinear density one hA h (separated le_rfl) hγ

#print axioms density
#print axioms one
#print axioms separated
#print axioms slope
#print axioms strict
#print axioms minimax
#print axioms order_cost
#print axioms positive_gap
#print axioms mass_bound
#print axioms forced
#print axioms reversal
end
end Periodic.HalfLine

