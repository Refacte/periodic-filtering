import MatchedCell
namespace Periodic.MatchedAngle
noncomputable section
open Real Periodic.MatchedCell
set_option maxHeartbeats 1500000
variable {v u z : ℝ}

theorem log_step (hv : 0 < v) (u : ℝ) :
    L v u = log ((u+(u^2+v)/2)^2+v) - log (u^2+v) := by
  rw [← log_div (by positivity) (by positivity),L]
  congr 1
  field_simp
  ring

theorem angle (hv : 0 < v) (hu : -1 ≤ u) :
    arctan (√v/(2+u)) = arctan ((u+(u^2+v)/2)/√v) - arctan (u/√v) := by
  let x := (u+(u^2+v)/2)/√v
  let y := u/√v
  have hp : 0 < 2+u := by linarith
  have he : 1-x*(-y) = (2+u)*(u^2+v)/(2*v) := by
    unfold x y
    rw [mul_neg, div_mul_div_comm, ← sq, sq_sqrt hv.le]
    field_simp
    ring
  have h : x*(-y) < 1 := sub_pos.mp (by rw [he]; positivity)
  have ha : (x + -y)/(1-x*(-y)) = √v/(2+u) := by
    rw [he]
    unfold x y
    field_simp
    rw [sq_sqrt hv.le]
    ring
  rw [← ha, ← arctan_add h, arctan_neg, ← sub_eq_add_neg]

theorem cell (hv : 0 < v) (hu : -1 ≤ u) :
    L v u = log ((u+(u^2+v)/2)^2+v) - log (u^2+v) ∧
    E v u = 2/√v * (arctan ((u+(u^2+v)/2)/√v) - arctan (u/√v)) + L v u/2 - 1 := by
  exact ⟨log_step hv u, by rw [E, angle hv hu]⟩

theorem endpoint (hv : 0 < v) (hz : 0 < z) :
    2/√v * (arctan (z/√v) - arctan (-1/√v)) + log ((z^2+v)/(1+v))/2 =
    2*π/√v - H v z := by
  have ha := arctan_inv_of_pos (by positivity : 0 < √v/z)
  rw [inv_div] at ha
  rw [H,ha,neg_div,arctan_neg,one_div,arctan_inv_of_pos (by positivity)]
  ring

#print axioms log_step
#print axioms angle
#print axioms cell
#print axioms endpoint
end
end Periodic.MatchedAngle
