import ShapeGeo
import ShapeInt
namespace Periodic.Shape
noncomputable section
open Frame Physical MeasureTheory Set ShapeCore ShapeGeo ShapeInt
set_option maxHeartbeats 1600000
variable {p : ℝ → ℝ}

theorem laws (hp : Continuous p) (hp' : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    (x y : ℝ) : Laws p x y := by
  let K := kernel p x y
  have g := cell hp x y
  have kl : K 0 = x := (values p x y).1
  have kr : K 1 = y := (values p x y).2
  have leftC : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
  have rightC : Continuous (fun t : ℝ => t) := continuous_id'
  have leftN (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have rightN (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ t := ht.1
  have hneg (t : ℝ) (ht : K t < 0) : sg (K t) = -1 := if_pos ht
  have hpos (t : ℝ) (ht : 0 < K t) : sg (K t) = 1 := if_neg ht.not_gt
  refine ⟨box g.cont leftC leftN weights.1,box g.cont rightC rightN weights.2,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hx
    exact strict g.cont leftC leftN weights.1 0 ⟨le_rfl,zero_le_one⟩
      (by norm_num) (hx.trans_eq kl.symm)
  · intro hy
    exact strict g.cont rightC rightN weights.2 1 ⟨zero_le_one,le_rfl⟩
      zero_lt_one (hy.trans_eq kr.symm)
  · intro hx hy
    have e (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : sg (K t) = -1 :=
      hneg t (middle g hp' le_rfl le_rfl (kl.trans_le hx) (kr.trans_le hy) t ht)
    have l := ShapeInt.constant zero_le_one (-1) e 1 0
    have r := ShapeInt.constant zero_le_one (-1) e 0 1
    rw [one] at l
    rw [two] at r
    norm_num at l r
    exact ⟨l.trans (by norm_num),r.trans (by norm_num)⟩
  · intro hx hh
    have h₀ : 0 ≤ deriv K 0 := by rw [show deriv K 0 = _ from (slopes hp x y).1]; linarith
    have e (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : 0 < K t := by
      have h : deriv K 0 * (t-0) < K t - K 0 := (between g hp' le_rfl ht.2 ht.1).1
      linarith only [h,mul_nonneg h₀ (sub_nonneg.mpr ht.1.le),kl,hx]
    have r := ShapeInt.constant (K:=K) zero_le_one 1
      (fun t ht => hpos t (e t (Ioo_subset_Ioc_self ht))) 0 1
    rw [two] at r
    norm_num at r
    exact ⟨(e 1 ⟨zero_lt_one,le_rfl⟩).trans_eq kr,r⟩
  · intro hy hh
    have h₁ : deriv K 1 ≤ 0 := by rw [show deriv K 1 = _ from (slopes hp x y).2]; linarith
    have e (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : 0 < K t := by
      have h : K 1 - K t < deriv K 1 * (1-t) := (between g hp' ht.1 le_rfl ht.2).2
      linarith only [h,mul_nonpos_of_nonpos_of_nonneg h₁ (sub_nonneg.mpr ht.2.le),kr,hy]
    have l := ShapeInt.constant (K:=K) zero_le_one 1
      (fun t ht => hpos t (e t (Ioo_subset_Ico_self ht))) 1 0
    rw [one] at l
    norm_num at l
    exact ⟨(e 0 ⟨le_rfl,zero_lt_one⟩).trans_eq kl,l⟩
  · intro hx hy
    obtain ⟨a,ha,hl,hr⟩ := to_neg g hp' (hx.trans_eq kl.symm) (kr.trans_lt hy)
    have e := ShapeInt.switch g.cont ha 1 (-1)
      (fun t ht => hpos t (hl t ht)) (fun t ht => hneg t (hr t ht))
    have l := e 1 0
    have r := e 0 1
    rw [one] at l
    rw [two] at r
    exact ⟨a,ha,l.trans (by ring),r.trans (by ring)⟩
  · intro hx hy
    obtain ⟨a,ha,hl,hr⟩ := to_pos g hp' (kl.trans_lt hx) (hy.trans_eq kr.symm)
    have e := ShapeInt.switch g.cont ha (-1) 1
      (fun t ht => hneg t (hl t ht)) (fun t ht => hpos t (hr t ht))
    have l := e 1 0
    have r := e 0 1
    rw [one] at l
    rw [two] at r
    exact ⟨1-a,⟨sub_pos.mpr ha.2,sub_lt_self _ ha.1⟩,l.trans (by ring),r.trans (by ring)⟩
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((leftC.mul hp).intervalIntegrable 0 1)
      (fun t ht => mul_pos (sub_pos.mpr ht.2) (hp' t ht)) zero_lt_one
  · exact intervalIntegral.intervalIntegral_pos_of_pos_on
      ((rightC.mul hp).intervalIntegrable 0 1)
      (fun t ht => mul_pos ht.1 (hp' t ht)) zero_lt_one

#print axioms laws
end
end Periodic.Shape
