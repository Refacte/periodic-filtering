import ArcCost

namespace Periodic.ArcPrice
noncomputable section
open Set MeasureTheory Frame ArcCost ClipChord
set_option maxHeartbeats 2000000

def total (K L : ℝ → ℝ) := ((∫ t in (0:ℝ)..1, t*sg (K t)) +
    (∫ t in (0:ℝ)..1, (1-t)*sg (L t)))/2

theorem diff {K J w : ℝ → ℝ} (a : Continuous K) (b : Continuous J)
    (cw : Continuous w) (hw : ∀ t ∈ Icc (0:ℝ) 1, |w t| ≤ 1) :
    |(∫ t in (0:ℝ)..1, w t * sg (K t)) - (∫ t in (0:ℝ)..1, w t * sg (J t))| ≤
    2*volume.real (mismatch K J) := by
  have i := ShapeInt.integrable a cw 0 1
  have j := ShapeInt.integrable b cw 0 1
  let f := fun t => w t * sg (K t) - w t * sg (J t)
  have k : IntervalIntegrable f volume 0 1 := i.sub j
  have d : IntegrableOn f (Icc (0:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp k
  have sub : mismatch K J ⊆ Icc 0 1 := inter_subset_left
  have m := measured a b
  rw [← intervalIntegral.integral_sub i j, ArcCost.restrict a b (f:=f)
    (fun t z => by unfold f;rw [z,sub_self])]
  apply le_trans abs_integral_le_integral_abs
  have e : 2*volume.real (mismatch K J) = ∫ _ in mismatch K J, (2:ℝ) := by
    rw [setIntegral_const,smul_eq_mul,mul_comm]
  rw [e]
  have u : IntegrableOn (fun t => |f t|) (mismatch K J) volume := (d.mono_set sub).abs
  apply setIntegral_mono_on u (continuous_const.integrableOn_Icc.mono_set sub) m
  intro t ht
  have h := abs_le.mp (hw t ht.1)
  change |w t * sg (K t) - w t * sg (J t)| ≤ 2
  apply abs_le.mpr
  unfold sg
  split <;> split <;> constructor <;> linarith [h.1,h.2]

theorem variation {K J L M : ℝ → ℝ} (a : Continuous K) (b : Continuous J)
    (c : Continuous L) (d : Continuous M) :
    |total K L-total J M| ≤ volume.real (mismatch K J)+volume.real (mismatch L M) := by
  have i := diff a b continuous_id' (by
    intro t ht; exact abs_le.mpr ⟨by linarith [ht.1],ht.2⟩)
  have j := diff c d (show Continuous (fun t : ℝ => 1-t) from continuous_const.sub continuous_id')
    (by intro t ht; apply abs_le.mpr; constructor <;> linarith [ht.1,ht.2])
  unfold total
  rw [abs_le] at i j ⊢
  constructor <;> linarith [i.1,i.2,j.1,j.2]

theorem incident {K D W J L F V M : ℝ → ℝ} {P Q g h l r x y : ℝ}
    (c : Local.Cell K D W) (p : 0 < P) (w : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t)
    (arc : Arc K l r) (hg : 0 < g) (width : g ≤ r-l) (a : Continuous J)
    (e : Local.Cell L F V) (q : 0 < Q) (v : ∀ t ∈ Ioo (0:ℝ) 1, Q ≤ V t)
    (arc' : Arc L x y) (hh : 0 < h) (width' : h ≤ y-x) (b : Continuous M) :
    (total K L-total J M)^2 ≤
      16*(1/(P*g)+1/(Q*h))*(energy K J+energy L M) := by
  have i := cell c p.le w arc hg.le width a
  have j := cell e q.le v arc' hh.le width' b
  have n := variation c.cont a e.cont b
  rw [← sq_abs]
  apply le_trans (pow_le_pow_left₀ (abs_nonneg _) n 2)
  apply SoftArc.incident (mul_pos p hg) (mul_pos q hh)
  linarith only [i,j]

#print axioms diff
#print axioms variation
#print axioms incident
end
end Periodic.ArcPrice
