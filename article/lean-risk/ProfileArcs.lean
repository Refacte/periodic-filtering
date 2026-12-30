import ProfileList
namespace Periodic.ProfileArcs
noncomputable section
open ProfileD ProfileList ProfileCell ProfileFormula Set
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

def code (x y t : ℤ) := ((1000-t)*x+t*y)*1000 - t*(1000-t)*D
def lo (n : ℕ) : ℤ := if n = 0 then 314 else 220
def hi (n : ℕ) : ℤ := if n = 0 then 315 else 270
def el (n : ℕ) : ℤ := if n = 0 then 248 else 245
def eu (n : ℕ) : ℤ := if n = 0 then 249 else 255

def test (n : ℕ) := decide (0 < code (L n) (L (n+1)) (lo n) ∧
  code (H n) (H (n+1)) (hi n) < 0 ∧ 0 < code (L n) (L (n+1)) (1000-el n) ∧
  code (H n) (H (n+1)) (1000-eu n) < 0)

theorem finite : ∀ n : Fin 57, test n = true := by decide +kernel

theorem signs (n : ℕ) : test n = true := by
  by_cases hn : n < 57
  · exact finite ⟨n,hn⟩
  have h₁ : min n 56 = 56 := by omega
  have h₂ : min (n+1) 56 = 56 := by omega
  have h := finite ⟨56, by decide⟩
  unfold test lo hi el eu L H
  rw [h₁,h₂]
  simp only [if_neg (show n ≠ 0 by omega)]
  exact h

theorem decode (x y t : ℤ) :
    K (v x) (v y) ((t:ℝ)/1000) = (code x y t : ℝ)/10000000000000000000000000000000000 := by
  rw [formula]
  unfold code v D
  push_cast
  ring

theorem monotone {x y z w t : ℝ} (hx : x ≤ z) (hy : y ≤ w)
    (ht : t ∈ Icc (0:ℝ) 1) : K x y t ≤ K z w t := by
  rw [formula,formula]
  exact sub_le_sub (add_le_add
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)) le_rfl

theorem signed {x y : ℝ} (n : ℕ) (hx : x ∈ Icc (v (L n)) (v (H n)))
    (hy : y ∈ Icc (v (L (n+1))) (v (H (n+1)))) :
    0 < K x y ((lo n:ℝ)/1000) ∧ K x y ((hi n:ℝ)/1000) < 0 ∧
    0 < K x y (1-(el n:ℝ)/1000) ∧ K x y (1-(eu n:ℝ)/1000) < 0 := by
  have hh := signs n
  unfold test at hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := of_decide_eq_true hh
  have low (t : ℤ) (ht : (t:ℝ)/1000 ∈ Icc (0:ℝ) 1)
      (hc : 0 < code (L n) (L (n+1)) t) : 0 < K x y ((t:ℝ)/1000) := by
    apply lt_of_lt_of_le _ (monotone hx.1 hy.1 ht)
    rw [decode]
    exact div_pos (Int.cast_pos.mpr hc) (by norm_num)
  have high (t : ℤ) (ht : (t:ℝ)/1000 ∈ Icc (0:ℝ) 1)
      (hc : code (H n) (H (n+1)) t < 0) : K x y ((t:ℝ)/1000) < 0 := by
    apply lt_of_le_of_lt (monotone hx.2 hy.2 ht)
    rw [decode]
    exact div_neg_of_neg_of_pos (by exact_mod_cast hc) (by norm_num)
  have e (m : ℤ) : 1-(m:ℝ)/1000 = ((1000-m:ℤ):ℝ)/1000 := by push_cast; ring
  rw [e,e]
  refine ⟨low _ ?_ h₁,high _ ?_ h₂,low _ ?_ h₃,high _ ?_ h₄⟩ <;>
    by_cases h : n = 0 <;> norm_num [lo,hi,el,eu,h,mem_Icc]

theorem enclosure {x y : ℝ} (n : ℕ) (hx : x ∈ Icc (v (L n)) (v (H n)))
    (hy : y ∈ Icc (v (L (n+1))) (v (H (n+1))))
    (gx : x ∈ Ioo (0:ℝ) (1/4)) (gy : y ∈ Ioo (0:ℝ) (1/4)) :
    t₀ x y ∈ Ioo ((lo n:ℝ)/1000) ((hi n:ℝ)/1000) ∧
    1-t₁ x y ∈ Ioo ((el n:ℝ)/1000) ((eu n:ℝ)/1000) := by
  obtain ⟨_,hm,_,hr⟩ := roots gx gy
  obtain ⟨h₁,h₂,h₃,h₄⟩ := signed n hx hy
  rw [hr] at h₁ h₂ h₃ h₄
  have hneg (t : ℝ) (h : (t-t₀ x y)*(t-t₁ x y)<0) :
      t₀ x y < t ∧ t < t₁ x y := by
    rcases mul_neg_iff.mp h with a|a <;> constructor <;> linarith
  have hl : (lo n:ℝ)/1000 < (hi n:ℝ)/1000 := by
    by_cases h : n=0 <;> norm_num [lo,hi,h]
  have he : (el n:ℝ)/1000 < (eu n:ℝ)/1000 := by
    by_cases h : n=0 <;> norm_num [el,eu,h]
  have v₁ := hneg _ h₂
  have v₂ := hneg _ h₄
  refine ⟨⟨?_,v₁.1⟩,⟨?_,by linarith⟩⟩
  · rcases mul_pos_iff.mp h₁ with a|a <;> linarith
  · rcases mul_pos_iff.mp h₃ with a|a <;> linarith

#print axioms finite
#print axioms signs
#print axioms decode
#print axioms monotone
#print axioms signed
#print axioms enclosure
end
end Periodic.ProfileArcs
