import CriticalPrecision
import CriticalVariation
namespace Periodic.CriticalEndpoints
open CriticalChains CriticalLog CriticalPolynomial CriticalTriangle
open CriticalVariation CriticalMagnitudes CriticalPrecision
noncomputable section
set_option maxHeartbeats 1000000
variable {r ε x y : ℝ} {d m M P : ℕ}

def paired (m M : ℕ) (x y : ℝ) : ℝ :=
  corrected m y - corrected m x - 2*M - 2

theorem perturb (hr : 1/2 ≤ r) (hu : r ≤ 4) (hm : 1 ≤ m) (hM : M = 32*m)
    (hε : 12*(M:ℝ)^2*ε ≤ 1) (hx : x ≤ a M) (hxd : a M-x ≤ M*ε)
    (hy : b r M ≤ y) (hyd : y ≤ b r M + 12*M*ε) :
    |paired m M x y - center r (poly coeff m) M| ≤ 117*(M:ℝ)^3*ε := by
  have h2 : 2 ≤ M := by omega
  obtain ⟨hl,hl',hd⟩ := negative h2 hε hx hxd
  obtain ⟨hg,hg',he⟩ := positive hr hu h2 hε hy hyd
  have h1 := (corrected_bound hm hM hl' hl).trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have h3 := (corrected_bound hm hM hg' hg).trans
    (mul_le_mul_of_nonneg_left he (by positivity))
  change |paired m M x y - paired m M (a M) (b r M)| ≤ _
  unfold paired
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, sub_sub_sub_comm]
  apply (abs_sub _ _).trans
  linarith only [h1,h3]

theorem rounded (hr : 1/2 ≤ r) (hu : r ≤ 4)
    (hd : 4 ≤ d) (hm : m = order d) (hM : M = 32*m) (hP : P = precision d M)
    (hy : b r M ≤ y) (hyd : y ≤ b r M + 12*M*(1/(2:ℝ)^P)) :
    |phase r - paired m M (CriticalNegative.value P M) y| ≤
      3/2*m*(1/8:ℝ)^m + 117*(M:ℝ)^3*(1/2^P) := by
  obtain ⟨hm',hM',_,_⟩ := count hd hm hM hP
  obtain ⟨_,hx,hxd⟩ := CriticalNegative.forward P M
  have h := perturb hr hu (show 1 ≤ m by omega) hM (mesh (by omega) hP) hx hxd hy hyd
  have ht := CriticalFive.sharpened (show 0 < r by linarith) hu (show 1 ≤ m by omega)
  rw [← hM] at ht
  rw [abs_sub_comm] at h
  exact (abs_sub_le _ _ _).trans (add_le_add ht h)

theorem reserve (hr : 1/2 ≤ r) (hu : r ≤ 4)
    (hd : 4 ≤ d) (hm : m = order d) (hM : M = 32*m) (hP : P = precision d M)
    (hy : b r M ≤ y) (hyd : y ≤ b r M + 12*M*(1/(2:ℝ)^P)) :
    |phase r - paired m M (CriticalNegative.value P M) y| + 5*((P:ℝ)+1)*(1/2^P)
      ≤ (1/(2:ℝ)^d)/8 := by
  obtain ⟨_,hM',_,hp⟩ := count hd hm hM hP
  have h := numerical (by omega) hp hP
  linarith only [h, tail hm, rounded hr hu hd hm hM hP hy hyd]

#print axioms perturb
#print axioms rounded
#print axioms reserve
end
end Periodic.CriticalEndpoints

