import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace Filter96.Branch96
set_option maxHeartbeats 1100000

theorem switchSplit (P R B a b x y D W : ℝ) (h : W^2 = D) :
    P+W*R-1+(B-y*W)*(a+b*W)+x+y*W =
    P-1+B*a+x-b*y*D + W*(R+B*b+(1-a)*y) := by rw [← h]; ring

theorem hatSplit (m l k D W : ℝ) (h : W^2 = D) :
    (l+k*W)^2-(m+W)^2 = l^2-m^2+(k^2-1)*D+2*(l*k-m)*W := by rw [← h]; ring

theorem branchChoice (m l k D W J : ℝ) (h : W^2 = D)
    (he : l^2-m^2+(k^2-1)*D = J) (ho : l*k = m) :
    (l+k*W)^2 - (m+W)^2 = J := by rw [hatSplit m l k D W h, he, ho]; ring

theorem normProduct (a b e f : ℝ) :
    (a+e)*(b+f)-a*b = (a+e)*f+e*b := by ring

theorem stepSmall (m r : ℝ) (hm : 37 ≤ m) (hr : r ≤ 91/100) :
    r*m ≤ m-3/2 := by nlinarith

theorem tailDecay (m : ℝ) (hm : 48 ≤ m) :
    91*(m+1)^2 < 100*m^2 := by nlinarith [sq_nonneg (m-48)]

theorem signMargin (a x : ℝ) (h0 : 248/1000 < a) (h1 : a < 249/1000)
    (he : |x-a| ≤ 44/1000 + 120*(2/100000+1/10^8)) :
    1/5 < x ∧ x < 3/10 := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> linarith

theorem residualToZero (d k : ℝ) (hd : 0 ≤ d) (hk : k < 1) (h : d ≤ k*d) :
    d = 0 := by nlinarith

#print axioms switchSplit
#print axioms hatSplit
#print axioms branchChoice
#print axioms normProduct
#print axioms stepSmall
#print axioms tailDecay
#print axioms signMargin
#print axioms residualToZero

end Filter96.Branch96
end
