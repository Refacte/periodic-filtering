import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
open Finset
namespace Filter101.Inversion101
set_option maxHeartbeats 2000000

theorem exchange (x y p : ℝ) (hp : p*p=1) :
    y+p*x=p*(x+p*y) := by linear_combination -y*hp

theorem meshUnit (u f e d s : ℝ) (he : 0 < e) (hd : 0 < d)
    (hu : u=e*f) (hs : s=d*e) : u/s=f/d := by
  rw [hu,hs]
  field_simp

theorem paritySelect (a b p : ℝ) (hp : p=1 ∨ p= -1) :
    (a+b+p*(a-b))/2 = if p=1 then a else b := by
  rcases hp with h|h <;> (rw [h]; norm_num)
  all_goals ring

theorem endpointCancel (x y p : ℝ) (hp : p^2=1) (h : y=p*x) :
    p*y-x=0 := by
  rw [h,← mul_assoc,← pow_two,hp]
  ring

theorem projection (x y a b r s e f g : ℝ)
    (hx : |x-a-r| ≤ e) (hy : |y-b-s| ≤ f)
    (hr : |r-s| ≤ g) : |(x-y)-(a-b)| ≤ e+f+g := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  obtain ⟨h3,h4⟩ := abs_le.mp hy
  obtain ⟨h5,h6⟩ := abs_le.mp hr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem absCut (K V : ℝ) (hk : (10:ℝ)^20 ≤ K) (hv : |V| ≤ (10:ℝ)^10) :
    0 < K+V := by
  linarith [(abs_le.mp hv).1]

theorem compareMiddle (x y d e : ℝ) (hd : 0 < d) (hy : e < y)
    (h : |x/d-y| ≤ e) : 0 < x := by
  have q : 0 < x/d := by linarith [(abs_le.mp h).1]
  rw [lt_div_iff₀ hd, zero_mul] at q
  exact q

theorem signPartition (S δ : ℝ) (p : Prop)
    (h0 : S < δ → p) (h1 : δ ≤ S → S ≤ 200 → p)
    (h2 : 200 ≤ S → p) : p := by
  rcases lt_or_ge S δ with h|h
  · exact h0 h
  exact (le_total S 200).elim (h1 h) h2

theorem rationalCover (L U c b w : ℝ) (hl : L ≤ c) (hu : c ≤ U)
    (h : U-L ≤ w) (hw : 0 < w) (hb : b=L-w) :
    b < c ∧ c-b ≤ 2*w := by constructor <;> linarith

#print axioms exchange
#print axioms meshUnit
#print axioms paritySelect
#print axioms endpointCancel
#print axioms projection
#print axioms absCut
#print axioms compareMiddle
#print axioms signPartition
#print axioms rationalCover

end Filter101.Inversion101
end
