import Curvature
import ArcCubic

namespace Periodic.ArcBridge
noncomputable section
open Set ArcCubic
set_option maxHeartbeats 2300000

variable {K L D F W P : ℝ → ℝ} {a b q ℓ : ℝ}

/-- Two convex cells with a common value and an allowed upward jump in
derivative. The second cell is nonnegative to the right of its zero. -/
theorem support (g : Local.Cell K D W) (h : Local.Cell L F P)
    (pw : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ W u) (pp : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ P u)
    (join : K 1 = L 0) (jump : D 1 ≤ F 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ka : K a=0) (lb : L b=0) : 0 ≤ L 1 := by
  have left := (Curvature.support g pw ha.1.le le_rfl ha.2).2
  have right := (Curvature.support h pp le_rfl hb.2.le hb.1).2
  have slope := Curvature.slopes_lower h pp le_rfl hb.2.le hb.1
  have s : D 1 ≤ F b := by linarith only [jump,slope]
  have v : 0 ≤ F b := by
    apply le_of_mul_le_mul_right _ (show 0 < (1-a)+b by linarith only [ha.2,hb.1])
    linarith only [left,right,join,ka,lb,mul_le_mul_of_nonneg_right s (sub_nonneg.mpr ha.2.le)]
  linarith only [lb,(Curvature.support h pp hb.1.le le_rfl hb.2).1,
    mul_nonneg v (sub_nonneg.mpr hb.2.le)]

def model (q ℓ c a b u : ℝ) := curve (-q*ℓ) a b u+q/2*(1+c*ℓ)*(u-a)*(u-b)
def speed (q ℓ c a b u : ℝ) := slope (-q*ℓ) a b u+
  (q/2*(1+c*ℓ)*(u-b)+q/2*(1+c*ℓ)*(u-a))

theorem subtract (g : Local.Cell K D W) (q ℓ c a b : ℝ) :
    Local.Cell (fun u => K u-model q ℓ c a b u) (fun u => D u-speed q ℓ c a b u)
      (fun u => W u-q*(1+ℓ*(c-u))) := by
  have e := Local.remove_quadratic (strip g (-q*ℓ) a b) (q/2*(1+c*ℓ)) a b
  convert e using 1
  · ext u
    unfold model
    ring
  · ext u
    unfold speed
    ring
  · ext u
    ring

theorem central (g : Local.Cell K D W) (h : Local.Cell L F P)
    (pw : ∀ u ∈ Ioo (0:ℝ) 1, q*(1+ℓ*(2-u)) ≤ W u)
    (pp : ∀ u ∈ Ioo (0:ℝ) 1, q*(1+ℓ*(1-u)) ≤ P u)
    (join : K 1 = L 0) (jump : D 1 ≤ F 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ka : K a=0) (lb : L (1-b)=0) :
    q*(2-a)*b*(3+ℓ*(2-a+b)) ≤ 6*L 1 := by
  have y : 1-b ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_lt_self _ hb.1⟩
  have u := subtract g q ℓ 2 a (2-b)
  have v := subtract h q ℓ 1 (a-1) (1-b)
  have m := support u v (fun w hw => sub_nonneg.mpr (pw w hw))
    (fun w hw => sub_nonneg.mpr (pp w hw)) (by
      rw [join];unfold model curve;ring) (by
      unfold speed ArcCubic.slope
      linarith only [jump]) ha y (by rw [ka];unfold model curve;ring)
      (by rw [lb];unfold model curve;ring)
  unfold model curve at m
  linarith only [m]

#print axioms support
#print axioms subtract
#print axioms central
end
end Periodic.ArcBridge
