import ShapeCore

namespace Periodic.ArcQuadratic
noncomputable section
open Set Physical
set_option maxHeartbeats 2200000

variable {p : ℝ → ℝ} {x y t e q Q : ℝ}

theorem firstRoot (hp : Continuous p) (ht : t ∈ Ioo (0:ℝ) 1)
    (kt : kernel p (x/2) (y/2) t = 0) :
    ∃ u ∈ Ioo (0:ℝ) 1, (1-t)*x+t*y=p u*t*(1-t) := by
  obtain ⟨u,hu,he⟩ := Local.divided (ShapeCore.cell hp 0 0) le_rfl le_rfl zero_lt_one
    (values p 0 0).1 (values p 0 0).2 t (Ioo_subset_Icc_self ht)
  refine ⟨u,hu,?_⟩
  unfold kernel at he kt
  linarith only [he,kt]

theorem two (hp : Continuous p) (h : ∀ v ∈ Ioo (0:ℝ) 1, q ≤ p v ∧ p v ≤ Q)
    (ht : 0 ≤ t) (he : 0 ≤ e) (hr : t < 1-e)
    (kt : kernel p (x/2) (y/2) t = 0) (ke : kernel p (x/2) (y/2) (1-e) = 0) :
    (q*t*(1-e) ≤ x ∧ x ≤ Q*t*(1-e)) ∧ (q*e*(1-t) ≤ y ∧ y ≤ Q*e*(1-t)) := by
  have g := ShapeCore.cell hp (x/2) (y/2)
  have h₁ := sub_le_self (1:ℝ) he
  obtain ⟨u,hu,ue⟩ := Local.divided g ht h₁ hr kt ke 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨v,hv,ve⟩ := Local.divided g ht h₁ hr kt ke 1 ⟨zero_le_one,le_rfl⟩
  rw [(values _ _ _).1] at ue
  rw [(values _ _ _).2] at ve
  have a := mul_nonneg ht (ht.trans hr.le)
  have b := mul_nonneg he (sub_nonneg.mpr (hr.le.trans h₁))
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [ue,mul_le_mul_of_nonneg_right (h u hu).1 a]
  · linarith only [ue,mul_le_mul_of_nonneg_right (h u hu).2 a]
  · linarith only [ve,mul_le_mul_of_nonneg_right (h v hv).1 b]
  · linarith only [ve,mul_le_mul_of_nonneg_right (h v hv).2 b]

theorem singleLeft (hp : Continuous p) (h : ∀ v ∈ Ioo (0:ℝ) 1, q ≤ p v)
    (ht : t ∈ Ioo (0:ℝ) 1) (hy : y ≤ 0) (kt : kernel p (x/2) (y/2) t = 0) :
    q*t ≤ x := by
  obtain ⟨v,hv,he⟩ := firstRoot hp ht kt
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr ht.2)).mp
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos ht.1.le hy,
    mul_le_mul_of_nonneg_right (h v hv) (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le))]

theorem singleRight (hp : Continuous p) (h : ∀ v ∈ Ioo (0:ℝ) 1, q ≤ p v)
    (he : e ∈ Ioo (0:ℝ) 1) (hx : x ≤ 0) (ke : kernel p (x/2) (y/2) (1-e) = 0) :
    q*e ≤ y := by
  have hu : 1-e ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr he.2,sub_lt_self _ he.1⟩
  obtain ⟨v,hv,eq⟩ := firstRoot hp hu ke
  apply (mul_le_mul_iff_right₀ hu.1).mp
  linarith only [eq,mul_nonpos_of_nonneg_of_nonpos he.1.le hx,
    mul_le_mul_of_nonneg_right (h v hv) (mul_nonneg he.1.le hu.1.le)]

#print axioms firstRoot
#print axioms two
#print axioms singleLeft
#print axioms singleRight
end
end Periodic.ArcQuadratic
