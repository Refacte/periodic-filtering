import PeakLocal
import PeakSlow
namespace Periodic.PeakRecord
noncomputable section
open PeakBridge PeakHeight PeakBase PeakSlow PoleLoss
set_option maxHeartbeats 3000000

/-- Final zero drop. Unlike the interior contacts these heights are
unscaled, with the original slow moment near one. -/
def Final (v d : ℝ) := ∃ a f t e r s x y z u : ℝ,
    Block a f t e (v+d) d ∧ Arcs r s ∧
    1-left r s ≤ right t e+d+0.0017 ∧
    (0 < r → 1.98*r*(1-s) ≤ 2*z) ∧
    x ≤ u+2.1/2+2*y-z ∧
    (y < 0 → f = 0 ∧ 0 < 1-a ∧
      (1-a ≤ 0.018 → (1-a)*(u-(1-a)*2.1) + a*(-y) ≤ (1-a)*x)) ∧
    (0 < z → (1-e)*z ≤ e*((1-e)*2.1/2 + max 0 (-y)))

/-- k=n+1, so ceil(k/2) fast poles and one slow pole. -/
def bank (n : ℕ) : PeakBridge.Grid ((n+2)/2) :=
  grid (k:=n+1) (by omega) (by omega)

structure Inputs (n : ℕ) (X d : ℕ → ℝ) : Prop where
  start : ∃ e y : ℝ, 0 ≤ e ∧ e ≤ 0.312 ∧ e*(1-e)^2 ≤ y ∧
    Ceiling (bank n) n y ∧ X 0 ≤ 2*e
  knots : ∀ i < n, PeakLocal.Contact (bank n) (n-(i+1)) (X i) (X (i+1)) (d (i+1))
  final : Final (X n) (d (n+1))

variable {n i : ℕ} {X d : ℕ → ℝ} {D : ℝ}

theorem record (a : Inputs n X d) : PeakCount.Record n X d := by
  obtain ⟨e,y,h₁,h₂,h₃,h₄,h₅⟩ := a.start
  refine ⟨⟨e,y,h₁,h₂,h₃,top (by omega) h₄,h₅⟩,?_,?_⟩
  · intro j hj
    exact PeakLocal.point (by omega) (a.knots j hj)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,g,h,b₁,b₂,u,v,w⟩ := a.final
    exact (PoleEnd.lower g h b₁ b₂ u v w).le

theorem active (a : Inputs n X d) (hw : D ≤ RateTransfer.dy (-(4^(n+2)))) (hi : i ≤ n) :
    D < d (i+1) := PeakCycle.active (PeakCount.pass (record a)) hw hi

/-- C is an attainable-count upper bound for banks with N poles.
Require availability only of elementary local data from the displayed
family at the feasible pole budgets. -/
def Family (N C : ℕ) (D : ℝ) := ∀ n : ℕ, (n+2)/2+1 ≤ N →
    ∃ X d, Inputs n X d ∧ ((∀ i ≤ n, D < d (i+1)) → n+1 ≤ C)

theorem count {N C : ℕ} (a : Family N C D) :
    PeakCount.Family ↑(2*(N-1):ℕ) C D := by
  intro n h
  have w : n+1 ≤ 2*(N-1) := Nat.cast_le.mp h
  obtain ⟨s,t,u,v⟩ := a n (by omega)
  exact ⟨s,t,record u,fun g => Nat.cast_le.mpr (v g)⟩

theorem sharp {N C : ℕ} (hp : 0 < D) (hu : D ≤ 1/2) (a : Family N C D)
    (rank : C ≤ 2*(N-1)) (hierarchy : C ≠ 0 → D < (1/400:ℝ)^(4^(C-1))) :
    min (2*(N-1)) ⌊RateWidth.width D - 1⌋₊ ≤ C ∧
    min ↑(2*(N-1):ℕ) (RateWidth.width D) - 2 < C ∧
    (C:ℝ) ≤ min ↑(2*(N-1):ℕ) (RateWidth.width D) :=
  PeakCount.sharp hp hu (count a) rank hierarchy

#print axioms record
#print axioms active
#print axioms count
#print axioms sharp
end
end Periodic.PeakRecord
