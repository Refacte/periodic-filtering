import ShapeInt
import ShapeCore

namespace Periodic.Tail
noncomputable section
open Physical Frame ShapeInt
set_option maxHeartbeats 1800000

variable {p K : ℝ → ℝ} {c x y M : ℝ}
def outward (K : ℝ → ℝ) := ∫ t in (0:ℝ)..1, (1-t)*sg (K t)

theorem reflect (K : ℝ → ℝ) :
    outward (fun t => K (1-t)) = ∫ t in (0:ℝ)..1, t*sg (K t) := by
  simpa only [sub_self,sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1) (fun t => t*sg (K t)) 1)

theorem initial (hk : Continuous K) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
    (hl : ∀ t ∈ Set.Icc 0 q, 0 ≤ K t) :
    2*q-q^2-1/2 ≤ outward K := by
  have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
  have E : (∫ t in (0:ℝ)..q, (1-t)*sg (K t)) = q-q^2/2 := by
    have H := constant hq.1 (1:ℝ)
      (fun t ht => if_neg (not_lt.mpr (hl t (Set.Ioo_subset_Icc_self ht))) :
        ∀ t ∈ Set.Ioo 0 q, sg (K t) = 1) 1 0
    rw [one] at H
    linarith
  have U : (∫ t in q..1, -(1-t)) ≤ ∫ t in q..1, (1-t)*sg (K t) := by
    apply intervalIntegral.integral_mono_on hq.2 (hw.neg.intervalIntegrable _ _)
      (integrable hk hw _ _)
    intro t ht
    unfold sg
    split <;> linarith [ht.2]
  have H := Local.line_int 1 0 q 1
  rw [one] at H
  rw [intervalIntegral.integral_neg,H] at U
  rw [outward,← intervalIntegral.integral_add_adjacent_intervals (integrable hk hw 0 q)
    (integrable hk hw q 1), E]
  linarith

theorem negative (hk : Continuous K) (hM : 0 < M)
    (hu : ∀ t ∈ Set.Icc (0:ℝ) 1, K t ≤ M*(2*t-1)) : outward K ≤ -1/4 := by
  have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
  have E : (∫ t in (0:ℝ)..1/2, (1-t)*sg (K t)) = -3/8 := by
    have H := constant (K:=K) (by norm_num : (0:ℝ) ≤ 1/2) (-1) (fun t ht => ?_) 1 0
    · rw [one] at H
      linarith
    · exact if_pos (lt_of_le_of_lt (hu t ⟨ht.1.le,by linarith [ht.2]⟩)
        (mul_neg_of_pos_of_neg hM (by linarith [ht.2])))
  have U : (∫ t in (1:ℝ)/2..1, (1-t)*sg (K t)) ≤ ∫ t in (1:ℝ)/2..1, 1-t := by
    apply intervalIntegral.integral_mono_on (by norm_num) (integrable hk hw _ _)
      (hw.intervalIntegrable _ _)
    intro t ht
    unfold sg
    split <;> linarith [ht.2]
  have H := Local.line_int 1 0 (1/2) 1
  rw [one] at H
  rw [H] at U
  rw [outward,← intervalIntegral.integral_add_adjacent_intervals (integrable hk hw 0 (1/2))
    (integrable hk hw (1/2) 1), E]
  linarith

theorem positive (hk : Continuous K) (hc : 0 < c) (hM : c/4 < M)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, M*(1-2*t)-c*t*(1-t)/2 ≤ K t) :
    0 < outward K := by
  let F (t : ℝ) := M*(1-2*t)-c*t*(1-t)/2
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨q,hq,he⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1/2)
    hF.continuousOn (show (0:ℝ) ∈ Set.Ioo (F (1/2)) (F 0) from
      ⟨by unfold F; linarith,by unfold F; linarith⟩)
  unfold F at he
  have hv : 0 < 2*q-q^2-1/2 := by
    apply pos_of_mul_pos_right _ hc.le
    linarith only [he,mul_pos (sub_pos.mpr hM) (show 0 < 1-2*q by linarith [hq.2])]
  refine lt_of_lt_of_le hv (initial hk ⟨hq.1.le,by linarith [hq.2]⟩ ?_)
  intro t ht
  refine le_trans ?_ (hl t ⟨ht.1,by linarith [ht.2,hq.2]⟩)
  have hu : t*(1-t) ≤ q*(1-q) := by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 1-t-q by linarith [ht.2,hq.2])]
  have hll : 1-2*q ≤ 1-2*t := by linarith [ht.2]
  linarith only [he,mul_le_mul_of_nonneg_left hu hc.le,
    mul_le_mul_of_nonneg_left hll (show 0 ≤ M by linarith)]

theorem repr (hp : Continuous p) (x y t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, kernel p x y t =
      (1-t)*x+t*y-p r*t*(1-t)/2 := by
  obtain ⟨r,hr,e⟩ := Local.divided (ShapeCore.cell hp 0 0) le_rfl le_rfl zero_lt_one
    (values _ _ _).1 (values _ _ _).2 t ht
  exact ⟨r,hr,by rw [chord,e];ring⟩

theorem below (hp : Continuous p) (hu : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ≤ c)
    (x y t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t)*x+t*y-c*t*(1-t)/2 ≤ kernel p x y t := by
  obtain ⟨r,hr,e⟩ := repr hp x y t ht
  linarith only [e,mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hu r hr) ht.1) (sub_nonneg.mpr ht.2)]

theorem above (hp : Continuous p) (hu : ∀ t ∈ Set.Ioo (0:ℝ) 1, 0 < p t)
    (x y t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    kernel p x y t ≤ (1-t)*x+t*y := by
  obtain ⟨r,hr,e⟩ := repr hp x y t ht
  linarith only [e,mul_nonneg (mul_nonneg (hu r hr).le ht.1) (sub_nonneg.mpr ht.2)]

theorem price (hp : Continuous p) {c x y q : ℝ} (hc : 0 < c)
    (hu : ∀ t ∈ Set.Ioo (0:ℝ) 1, p t ≤ c)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (hx : c*q/2 ≤ x) (hy : 0 ≤ y) :
    2*q-q^2-1/2 ≤ Frame.left p x y := by
  apply initial (ShapeCore.cell hp x y).cont hq
  intro t ht
  have ht' := ht.2.trans hq.2
  apply le_trans _ (below hp hu x y t ⟨ht.1,ht'⟩)
  linarith only [mul_nonneg ht.1 hy, mul_le_mul_of_nonneg_left
    ((show c*t/2 ≤ c*q/2 by linarith only [mul_le_mul_of_nonneg_left ht.2 hc.le]).trans hx)
    (sub_nonneg.mpr ht')]

#print axioms reflect
#print axioms initial
#print axioms negative
#print axioms positive
#print axioms repr
#print axioms below
#print axioms above
#print axioms price
end
end Periodic.Tail
