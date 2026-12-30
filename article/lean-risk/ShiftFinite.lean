import ShiftPair
import FiniteDual

namespace Periodic.ShiftFinite
noncomputable section
open Grid Frame Finset MeasureTheory
set_option maxHeartbeats 1800000
variable {P : Physical.Cells} {N : ℕ} {D : ℝ} {x y z : Path} {p : ℝ → ℝ}

theorem joins (hp : ∀ i < N, Continuous (P i))
    (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (g : ShiftPair.Pair P N D x y z) :
    Weak.joins N (Dual.witness P x z) z (Dual.slope P x z) := by
  intro i hi
  obtain ⟨hd,hl,h0,h1,d0,d1,_⟩ := Primal.piece (hp i hi) (hq i hi)
    (x i) (x (i+1)) (z i) (z (i+1))
  refine ⟨hd,hl,h0,h1,d0.trans ?_,d1.trans ?_⟩
  · by_cases he : i = 0
    · subst i; rfl
    rw [Dual.slope,if_neg he]
    change z (i+1)-z i-A P x i = _
    linarith only [g.balance i (by omega) hi]
  · rw [Dual.slope,if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel]
    rfl

theorem equality (hp : ∀ i < N, Continuous (P i))
    (hq : ∀ i < N, ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < P i t) (g : ShiftPair.Pair P N D x y z) :
    Weak.value P (Dual.witness P x z) N = J P N D x + ∑ i ∈ range (N+1), tap P N x i * y i := by
  rw [Weak.identity hp (joins hp hq g) g.ends,J,smooth,mul_sum,add_assoc,← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    obtain ⟨_,_,_,_,_,_,he⟩ := Primal.piece (hp i h) (hq i h)
      (x i) (x (i+1)) (z i) (z (i+1))
    unfold Physical.cost Physical.error Dual.witness
    apply intervalIntegral.integral_congr_ae_restrict
    rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [he] with t ht
    rw [ht,sg]
    split
    · rename_i ht'
      rw [neg_one_mul,abs_of_neg ht']
    · rename_i ht'
      rw [one_mul,abs_of_nonneg (le_of_not_gt ht')]
  · exact sum_congr rfl fun i hi => g.active i (Nat.le_of_lt_succ (mem_range.mp hi))

/-- The shifted sample box, with the unnormalized observation term.
Both endpoint taps participate, including when there is only one cell. -/
theorem strong (hn : 1 ≤ N) (hp : Continuous p)
    (hq : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t)
    (hD : 0 ≤ D) (hy : ∀ i, |y i| ≤ 1/32) :
    ∃ (x : Path) (f : ℝ → ℝ), Quartic.admits N x ∧
      Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧
      (∀ i : ℕ, i ≤ N → y i - D ≤ f i ∧ f i ≤ y i) ∧
      (∫ t in (0:ℝ)..(N:ℝ), f t * p t) = J (Physical.cells p) N D x +
        ∑ i ∈ range (N+1), tap (Physical.cells p) N x i * y i := by
  have hc := FiniteDual.continuous_cells hp N
  have he := Cutoff.positive hq
  obtain ⟨a,u,g⟩ := ShiftPair.attain hn hc he hD hy
  obtain ⟨f,hf,hl,eq,hval⟩ := Glue.exists_signal hn (joins hc he g)
  refine ⟨a,f,g.ends,hf,hl,?_,?_⟩
  · intro i hi
    rw [hval i hi]
    exact g.box i hi
  · exact (GlobalSum.apply_cells hp hf.continuous N _ eq).trans (equality hc he g)

#print axioms joins
#print axioms equality
#print axioms strong
end
end Periodic.ShiftFinite
