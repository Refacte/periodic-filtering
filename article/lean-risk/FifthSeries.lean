import FifthOrbit
import FifthCell

namespace Periodic.FifthSeries
noncomputable section
open Finset Periodic.FifthOrbit
set_option maxHeartbeats 1200000

/-- The coefficient before multiplication by the fourth power of pi. -/
def K : ℝ := ∑' i, term i

theorem error (i : ℕ) : |term i-(2/3)*delta i| ≤ 11*(delta i)^2 :=
  Periodic.FifthCell.deviation (increments i).1 (increments i).2 (estimate i).1 (estimate i).2

theorem series : Summable term := by
  refine Summable.of_nonneg_of_le (fun i => (positive i).le) ?_
    (sum_delta.summable.mul_left 5)
  intro i
  have t := (abs_le.mp (error i)).2
  obtain ⟨a,b⟩ := increments i
  nlinarith

theorem strict : 0 < K :=
  series.tsum_pos (fun i => (positive i).le) 0 (positive 0)

theorem shifted (m i : ℕ) :
    |term (i+m)-(2/3)*delta (i+m)| ≤ 22*(h m)^2*delta (i+m) := by
  refine (error _).trans ?_
  have a : h (i+m) ≤ h m := decreasing (Nat.le_add_left m i)
  have b : h (i+m+1) ≤ h m :=
    decreasing ((Nat.le_add_left m i).trans (Nat.le_succ _))
  have l : delta (i+m) ≤ 2*(h m)^2 := by
    rw [(orbit _).2.2]
    nlinarith [(orbit (i+m)).1, (orbit (i+m+1)).1]
  nlinarith [mul_le_mul_of_nonneg_right l (increments (i+m)).1.le]

theorem remainder (m : ℕ) :
    |(∑' i, term (i+m)) - (2/3)*h m| ≤ 22*(h m)^3 := by
  have d := tail_delta m
  have t : Summable (fun i => term (i+m)) := (summable_nat_add_iff m).mpr series
  have l : (2/3-22*(h m)^2)*h m ≤ ∑' i, term (i+m) := by
    rw [← (d.mul_left (2/3-22*(h m)^2)).tsum_eq]
    apply Summable.tsum_le_tsum _ (d.mul_left _).summable t
    intro i
    linarith [(abs_le.mp (shifted m i)).1]
  have u : (∑' i, term (i+m)) ≤ (2/3+22*(h m)^2)*h m := by
    rw [← (d.mul_left (2/3+22*(h m)^2)).tsum_eq]
    apply Summable.tsum_le_tsum _ t (d.mul_left _).summable
    intro i
    linarith [(abs_le.mp (shifted m i)).2]
  rw [abs_le]
  constructor <;> linarith

/-- An a posteriori enclosure using m terms and the next critical height. -/
theorem certificate (m : ℕ) :
    |K - ((∑ i ∈ range m, term i) + (2/3)*h m)| ≤ 22*(h m)^3 := by
  unfold K
  rw [← series.sum_add_tsum_nat_add m, add_sub_add_left_eq_sub]
  exact remainder m

#print axioms error
#print axioms series
#print axioms strict
#print axioms shifted
#print axioms remainder
#print axioms certificate
end
end Periodic.FifthSeries
