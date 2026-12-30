import CriticalChains
namespace Periodic.InverseBox
noncomputable section
set_option maxHeartbeats 1200000
variable {L U a b J ε : ℝ}

/-- `a,b` enclose pi and `L,U` enclose the phase length. -/
def value (x y : ℝ) : ℝ := 4*x^2/y^2

theorem fourth (he : 0 ≤ ε) (he' : ε ≤ 1) : (1+ε/8)^4 ≤ 1+ε := by
  have h1 : (1+ε/8)^2 ≤ 1+ε/3 := by nlinarith
  have h2 : (1+ε/3)^2 ≤ 1+ε := by nlinarith
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans h2

theorem lower (hj : 0 < J) (hu : J ≤ U)
    (hw : U-L ≤ J*ε/32) (he' : ε ≤ 1) :
    0 < L ∧ J/2 ≤ L := by
  have h := mul_le_mul_of_nonneg_left he' hj.le
  constructor <;> linarith

theorem relative (hj : 0 < J) (hu : J ≤ U) (hw : U-L ≤ J*ε/32)
    (ha : 3 ≤ a) (hb : a ≤ b) (hp : b-a ≤ ε/64) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    b*U ≤ (1+ε/8)^2*(a*L) := by
  obtain ⟨hl,hj'⟩ := lower hj hu hw he'
  have h1 : b ≤ (1+ε/8)*a := by
    linarith only [hp,mul_le_mul_of_nonneg_left ha he,he]
  have h2 : U ≤ (1+ε/8)*L := by
    linarith only [hw,mul_le_mul_of_nonneg_left hj' he,mul_nonneg he hl.le]
  have h3 : 0 < a := by linarith
  have h4 : 0 ≤ b := h3.le.trans hb
  have h5 : 0 ≤ U := hj.le.trans hu
  exact (mul_le_mul h1 h2 h5 (h4.trans h1)).trans_eq (by ring)

theorem width (hj : 0 < J) (hu : J ≤ U) (hw : U-L ≤ J*ε/32)
    (ha : 3 ≤ a) (hb : a ≤ b) (hp : b-a ≤ ε/64) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    value b L / value a U ≤ 1+ε := by
  have h1 := relative hj hu hw ha hb hp he he'
  have hl := (lower hj hu hw he').1
  have hU := hj.trans_le hu
  have h2 : 0 < a := by linarith
  have h3 := h2.trans_le hb
  have h4 := pow_le_pow_left₀ (show 0 ≤ b*U by positivity) h1 2
  have h5 := mul_le_mul_of_nonneg_right (fourth he he') (sq_nonneg (a*L))
  unfold value
  field_simp
  linarith only [h4,h5]

theorem enclosure {π₀ m₀ : ℝ} (hp : 0 < a) (hl : 0 < L)
    (hπ : a ≤ π₀) (hπ' : π₀ ≤ b) (hm : L ≤ m₀) (hm' : m₀ ≤ U) :
    value a U ≤ value π₀ m₀ ∧ value π₀ m₀ ≤ value b L := by
  have hm₀ := hl.trans_le hm
  have hπ₀ := hp.trans_le hπ
  have hu := hm₀.trans_le hm'
  unfold value
  constructor <;> gcongr

#print axioms fourth
#print axioms lower
#print axioms relative
#print axioms width
#print axioms enclosure
end
end Periodic.InverseBox

