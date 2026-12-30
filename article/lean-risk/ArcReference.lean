import ArcStart

namespace Periodic.ArcReference
noncomputable section
open Set
set_option maxHeartbeats 3000000

structure Profile (U B : ℝ) (T E : ℕ → ℝ) : Prop where
  floor : 0.026153 ≤ U
  nonneg : 0 ≤ B
  eq : B^2 = 2*U+U^2
  flat : ArcAssembly.Flat T E
  init : 0.314 ≤ T 0 ∧ T 0 ≤ 0.315
  term : 0.248 ≤ E 0 ∧ E 0 ≤ 0.249
  prod : T 0*(1-E 0) = (1+U)*B
  balance : (1-T 0)^2 = 2*B-B^2+U^2+(E 0)^2

variable {U B a b d : ℝ} {T E : ℕ → ℝ}

theorem bounds (p : Profile U B T E) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (hd : U^2 ≤ d) (al : d < (1-a)^2) (eq : a^2+b^2=1+2*d) :
    0.23621 ≤ T 0*(1-E 0) ∧ 0.40808 ≤ (1-T 0)^2-(E 0)^2 ∧
    T 0*(1-E 0) < (2-a)*b ∧ 1.256 ≤ 2-a+b ∧
    (1-T 0)^2-(E 0)^2 < 2*b-b^2+d := by
  have hu : 0 ≤ U := by linarith only [p.floor]
  have hl : 0.230195 ≤ B := by
    by_contra! k
    linarith only [pow_le_pow_left₀ p.nonneg k.le 2,p.eq,p.floor,
      pow_le_pow_left₀ (by norm_num) p.floor 2]
  have ha' : U < 1-a := by
    by_contra! k
    linarith only [hd,al,pow_le_pow_left₀ (sub_nonneg.mpr ha.2.le) k 2]
  have hb' : B < b := by
    by_contra! k
    linarith only [eq,p.eq,hd,pow_le_pow_left₀ hb.1.le k 2,
      pow_lt_pow_left₀ (show a < 1-U by linarith only [ha']) ha.1.le (by decide : (2:ℕ) ≠ 0)]
  refine ⟨?_,?_,?_,by linarith only [ha',hb',hl,p.floor],?_⟩
  · rw [p.prod]
    linarith only [mul_le_mul (add_le_add_right p.floor 1) hl (by norm_num)
      (by linarith only [hu])]
  · linarith only [p.balance,pow_le_pow_left₀ (by norm_num) p.floor 2,
      pow_le_pow_left₀ (show 0 ≤ 1-B by linarith only [hb',hb.2]) (sub_le_sub_left hl 1) 2]
  · rw [p.prod]
    linarith only [mul_lt_mul_of_pos_left hb' (show 0 < 1+U by linarith only [hu]),
      mul_lt_mul_of_pos_right ha' hb.1]
  · linarith only [p.balance,hd,pow_lt_pow_left₀ (sub_lt_sub_left hb' 1)
      (sub_nonneg.mpr hb.2.le) (by decide : (2:ℕ) ≠ 0)]

#print axioms bounds
end
end Periodic.ArcReference
