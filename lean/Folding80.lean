import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter80.Folding
set_option maxHeartbeats 950000

theorem smooth {t : ℝ} (hl : 0 ≤ t) (hh : t ≤ 1) :
    0 ≤ t^2*(3-2*t) ∧ t^2*(3-2*t) ≤ 1 ∧
    0 ≤ 6*t*(1-t) ∧ 6*t*(1-t) ≤ 3/2 ∧ |6-12*t| ≤ 6 := by
  refine ⟨mul_nonneg (sq_nonneg _) (by linarith), ?_, by nlinarith,
    by nlinarith [sq_nonneg (t-1/2)], abs_le.mpr ⟨by linarith, by linarith⟩⟩
  nlinarith [mul_nonneg (sq_nonneg (1-t)) (show 0 ≤ 1+2*t by linarith)]

theorem endpoints {t f h : ℝ} (hl : 0 ≤ t) (hh : t ≤ 1)
    (hf : |f| ≤ 1) (hg : |h| ≤ 1) :
    |t*f+(1-t)*h| ≤ 1 := by
  obtain ⟨a,b⟩ := abs_le.mp hf
  obtain ⟨c,d⟩ := abs_le.mp hg
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left a hl,
      mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hh)]
  · nlinarith [mul_le_mul_of_nonneg_left b hl,
      mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hh)]

theorem commutator {w a b c d : ℝ} (ha : |a| ≤ 3/2) (hb : |b| ≤ 6)
    (hc : |c| ≤ 5*w/4) (hd : |d| ≤ 3*w/8) :
    |2*a*c+b*d| ≤ 6*w := by
  have j := abs_add_le (2*a*c) (b*d)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at j
  have p := mul_le_mul ha hc (abs_nonneg _) (by norm_num)
  have q := mul_le_mul hb hd (abs_nonneg _) (by norm_num)
  linarith

theorem foldGap {w p R f q : ℝ} (hp : p ≤ 1/8) (hw : 0 ≤ w)
    (hf : R-f ≤ 3*w/8) (hq : f-q ≤ 3*w/16)
    (hm : q ≤ (1+6*w)*p) :
    R-p ≤ 21*w/16 := by nlinarith

theorem upperCell {u v h : ℝ} (h₁ : 0 ≤ h) (h₂ : u ≤ 0) (h₃ : v ≤ 0)
    (x : ℝ) (hl : 0 ≤ x) (hr : x ≤ h) :
    (h-x)*u+x*v+h*x*(h-x)/2 ≤ h^3/8 := by
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) h₂,
    mul_nonpos_of_nonneg_of_nonpos hl h₃,mul_nonneg h₁ (sq_nonneg (h-2*x))]

#print axioms smooth
#print axioms endpoints
#print axioms commutator
#print axioms foldGap
#print axioms upperCell
end Filter80.Folding
end
