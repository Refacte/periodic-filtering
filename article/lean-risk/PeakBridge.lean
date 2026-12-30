import PeakCount
import PoleMixture
namespace Periodic.PeakBridge
noncomputable section
open PeakBase PolePower Real
set_option maxHeartbeats 2500000

/-- Here N is the number of spikes, excluding the slow term. The
background can take arbitrary values in the stated interval. -/
structure Grid (N : ℕ) where
  bg : ℕ → ℝ
  small : ∀ d ≤ 4*N+1, 0.99 ≤ bg d
  large : ∀ d ≤ 4*N+1, bg d ≤ 1

variable {N m d : ℕ} (p : Grid N)

def mu (d : ℕ) : ℝ := p.bg d + PoleSeries.spikes N d

def ratio (d : ℕ) : ℝ := mu p (d-1)/mu p d

def speed (m : ℕ) : ℝ := PoleSchedule.rate (m/2)

theorem band (hd : d ≤ 4*N+1) :
    0.99*(2:ℝ)^F d ≤ mu p d ∧ mu p d ≤ 1.01*(2:ℝ)^F d :=
  PoleMixture.band N d hd (p.small _ hd) (p.large _ hd)

theorem pos (hd : d ≤ 4*N+1) : 0 < mu p d :=
  lt_of_lt_of_le (mul_pos (by norm_num) (zpow_pos (by norm_num) _)) (band p hd).1

theorem change (hd : d ≤ 4*N+1) :
    0.97*(2:ℝ)^(F (d-1)-F d) ≤ ratio p d ∧
    ratio p d ≤ 1.03*(2:ℝ)^(F (d-1)-F d) :=
  PoleMixture.ratio N d hd (p.small _ hd) (p.large _ hd)
    (p.small _ (by omega)) (p.large _ (by omega))

theorem value (m : ℕ) :
    (2:ℝ)^(F (2*m+1)-F (2*m+2)) = b m := by
  have g : (F (2*m+2):ℝ) - F (2*m+1) + 2 = 4^(m+2) := by
    exact_mod_cast growth m
  unfold b RateTransfer.dy gap
  rw [← Real.rpow_intCast]
  congr 1
  push_cast
  linarith only [g]

theorem primary (hd : 2*m+2 ≤ 4*N+1) :
    0.97*b m ≤ ratio p (2*m+2) ∧ ratio p (2*m+2) ≤ 1.03*b m := by
  have q := change p hd
  rw [show 2*m+2-1=2*m+1 by omega,value] at q
  exact q

theorem endpoint (hd : 2 ≤ 4*N+1) : b 0 * mu p 2 ≤ 1.01 := by
  have h := (band p hd).2
  have he : F 2 = (14:ℤ) := by norm_num [F,PoleSchedule.power,PoleSchedule.offset]
  rw [he] at h
  norm_num at h
  rw [PeakBase.first.2]
  linarith only [h]

theorem scale (m : ℕ) : 0 < speed m ∧ speed m ≤ 17*gap m := by
  let i := m/2
  have hl := (PoleSchedule.bounds i).1
  have hn : (62:ℝ) ≤ PoleSchedule.rate i := by exact_mod_cast hl
  refine ⟨by unfold speed;change 0 < (PoleSchedule.rate i:ℝ);linarith,?_⟩
  have h1 := PoleSchedule.scales i
  have eq : speed m = ↑(PoleSchedule.rate i) := rfl
  rw [eq]
  have ha : (PoleSchedule.rate i:ℝ) = 4*PoleSchedule.gap i+6 := by exact_mod_cast h1.1
  unfold gap
  rcases (show m=2*i ∨ m=2*i+1 by unfold i;omega) with h|h
  · have ht : (PoleSchedule.gap i:ℝ)+2 = 4^(2*i+2) := by exact_mod_cast h1.2.1
    rw [h]
    linarith only [ha,ht,hn]
  · have ht : (PoleSchedule.rate i:ℝ)+2 = 4^(2*i+3) := by exact_mod_cast h1.2.2
    rw [h,show 2*i+1+2=2*i+3 by omega]
    linarith only [ht,hn]

theorem secondary (hm : 0 < m) (hd : 2*m+2 ≤ 4*N+1) :
    ∃ l : ℕ, 62 ≤ l ∧ F (2*m+1)-F (2*m) = (l:ℤ) ∧
    ratio p (2*m+1) ≤ 1.03/(2:ℝ)^l := by
  let i := (m-1)/2
  refine ⟨PoleSchedule.rate i,(PoleSchedule.bounds i).1,?_⟩
  have h : F (2*m+1)-F (2*m) = (PoleSchedule.rate i:ℤ) := by
    rcases (show m = 2*i+1 ∨ m = 2*i+2 by unfold i;omega) with g|g
    · rw [show 2*m+1=4*i+2+1 by omega,show 2*m=4*i+2+0 by omega,
        localValue i 1 (by decide),localValue i 0 (by decide)]
      ring
    · rw [show 2*m+1=4*i+2+3 by omega,show 2*m=4*i+2+2 by omega,
        localValue i 3 (by decide),localValue i 2 (by decide)]
      norm_num
      ring
  have z := (change p (d:=2*m+1) (by omega)).2
  rw [Nat.add_sub_cancel,show F (2*m) - F (2*m+1) = -(PoleSchedule.rate i:ℤ) by omega,
    zpow_neg,zpow_natCast,← div_eq_mul_inv] at z
  exact ⟨h,z⟩

#print axioms band
#print axioms pos
#print axioms change
#print axioms value
#print axioms primary
#print axioms endpoint
#print axioms scale
#print axioms secondary
end
end Periodic.PeakBridge
