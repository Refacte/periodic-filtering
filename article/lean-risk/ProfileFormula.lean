import ProfileCell
namespace Periodic.ProfileFormula
noncomputable section
open Set ProfileCell MeasureTheory Frame
set_option maxHeartbeats 2000000

def width (x y : ℝ) := Real.sqrt ((1+x-y)^2-4*x)
def t₀ (x y : ℝ) := (1+x-y-width x y)/2
def t₁ (x y : ℝ) := (1+x-y+width x y)/2

variable {x y : ℝ}

theorem roots (hx : x ∈ Ioo (0:ℝ) (1/4)) (hy : y ∈ Ioo (0:ℝ) (1/4)) :
    0 < t₀ x y ∧ t₀ x y < t₁ x y ∧ t₁ x y < 1 ∧
      ∀ t, K x y t = (t-t₀ x y)*(t-t₁ x y) := by
  have hd : 0 < (1+x-y)^2-4*x := by
    nlinarith [hx.2,hy.2,sq_nonneg (x-y)]
  have hw : width x y ^ 2 = (1+x-y)^2-4*x := Real.sq_sqrt hd.le
  have hp : 0 < width x y := Real.sqrt_pos_of_pos hd
  unfold t₀ t₁
  refine ⟨?_,by linarith,?_,?_⟩
  · have h : width x y < 1+x-y := by
      by_contra! hb
      have e := pow_le_pow_left₀ (by linarith [hx.1,hy.2] : 0 ≤ 1+x-y) hb 2
      linarith [hx.1]
    linarith
  · have h : width x y < 1-x+y := by
      by_contra! hb
      have e := pow_le_pow_left₀ (by linarith [hy.1,hx.2] : 0 ≤ 1-x+y) hb 2
      linarith [hy.1]
    linarith
  · intro t
    rw [formula]
    linarith only [hw]

theorem moment (hx : x ∈ Ioo (0:ℝ) (1/4)) (hy : y ∈ Ioo (0:ℝ) (1/4)) (u v : ℝ) :
    (∫ t in (0:ℝ)..1, Local.line u v t * sg (K x y t)) =
      (u+v)/2 - ((1-x+y)*u+(1+x-y)*v)*width x y := by
  obtain ⟨hl,hm,hr,he⟩ := roots hx hy
  have h₁ : ∀ t ∈ Ioo 0 (t₀ x y), sg (K x y t) = 1 := by
    intro t ht
    rw [he,sg,if_neg (mul_pos_of_neg_of_neg (sub_neg.mpr ht.2)
      (sub_neg.mpr (ht.2.trans hm))).not_gt]
  have h₂ : ∀ t ∈ Ioo (t₀ x y) (t₁ x y), sg (K x y t) = -1 := by
    intro t ht
    rw [he,sg,if_pos (mul_neg_of_pos_of_neg (sub_pos.mpr ht.1) (sub_neg.mpr ht.2))]
  have h₃ : ∀ t ∈ Ioo (t₁ x y) 1, sg (K x y t) = 1 := by
    intro t ht
    rw [he,sg,if_neg (mul_pos (sub_pos.mpr (hm.trans ht.1))
      (sub_pos.mpr ht.1)).not_gt]
  have hi := ShapeInt.integrable (cont x y) (Local.line_cont u v)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (t₁ x y)) (hi (t₁ x y) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (t₀ x y)) (hi (t₀ x y) (t₁ x y)),
    ShapeInt.constant hl.le _ h₁,ShapeInt.constant hm.le _ h₂,ShapeInt.constant hr.le _ h₃]
  unfold t₀ t₁
  ring

theorem explicit (hx : x ∈ Ioo (0:ℝ) (1/4)) (hy : y ∈ Ioo (0:ℝ) (1/4)) :
    a x y = 1/2-(1-x+y)*width x y ∧ b x y = 1/2-(1+x-y)*width x y := by
  have h₁ := moment hx hy 1 0
  have h₂ := moment hx hy 0 1
  rw [ShapeInt.one] at h₁
  rw [ShapeInt.two] at h₂
  simp only [mul_one,mul_zero,add_zero,zero_add] at h₁ h₂
  exact ⟨h₁,h₂⟩

#print axioms roots
#print axioms moment
#print axioms explicit
end
end Periodic.ProfileFormula
