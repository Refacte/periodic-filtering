import PoleSchedule
namespace Periodic.PolePower
noncomputable section
open PoleSchedule
set_option maxHeartbeats 2000000

def F (d : ℕ) : ℤ := if d < 2 then 0 else power ((d-2)/4) d

theorem ends {d : ℕ} (h : d ≤ 1) : F d = 0 ∧ ∀ i, 2*power i d ≤ -(rate i : ℤ) :=
  ⟨if_pos (by omega),fun _ => earlier (by omega)⟩

theorem localValue (i a : ℕ) (ha : a < 4) :
    F (4*i+2+a) = (offset i:ℤ) + (rate i:ℤ)*a := by
  unfold F
  rw [if_neg (by omega),show (4*i+2+a-2)/4=i by omega, center]

theorem designated {d n : ℕ} (hd : 2 ≤ d) (hn : d ≤ 4*n+1) :
    ∃ i < n, F d = power i d ∧ 14 ≤ F d ∧
        (∀ j ≤ i, power j d+14*((i:ℤ)-j) ≤ F d) ∧
        ∀ j > i, 2*power j d ≤ -(rate j : ℤ) := by
  let i := (d-2)/4
  have h : 4*i+2 ≤ d := by unfold i; omega
  have eq : F d = power i d := if_neg (by omega)
  refine ⟨i,by unfold i; omega,eq,?_,?_,?_⟩
  · let a := (d-2)%4
    have u : d=4*i+2+a := by unfold i a; omega
    rw [u,localValue i a (by unfold a; omega)]
    have b := bounds i
    have z : (0:ℤ) ≤ (rate i:ℤ)*a := by positivity
    omega
  · intro j hj
    rw [eq]
    exact PoleSchedule.after hj h
  · intro j hj
    exact earlier (by unfold i at hj; omega)

theorem first (i : ℕ) : F (4*i+2) - F (4*i+1) = (gap i : ℤ) := by
  rw [show F (4*i+2)=(offset i:ℤ) by simpa using localValue i 0 (by decide)]
  cases i with
  | zero => norm_num [offset,gap,F]
  | succ i =>
    rw [show 4*(i+1)+1=4*i+2+3 by omega,localValue i 3 (by decide),gap,offset]
    push_cast
    ring

theorem second (i : ℕ) : F (4*i+4) - F (4*i+3) = (rate i : ℤ) := by
  rw [show 4*i+4=4*i+2+2 by omega,show 4*i+3=4*i+2+1 by omega,
    localValue i 2 (by decide),localValue i 1 (by decide)]
  norm_num
  ring

theorem growth (m : ℕ) : F (2*m+2) - F (2*m+1) + 2 = (4:ℤ)^(m+2) := by
  let i := m/2
  rcases (show m=2*i ∨ m=2*i+1 by unfold i; omega) with h|h
  · rw [h,show 2*(2*i)+2=4*i+2 by omega,show 2*(2*i)+1=4*i+1 by omega,first]
    exact_mod_cast (scales i).2.1
  · rw [h,show 2*(2*i+1)+2=4*i+4 by omega,show 2*(2*i+1)+1=4*i+3 by omega,
       second,show 2*i+1+2=2*i+3 by omega]
    exact_mod_cast (scales i).2.2

/-- A unit cell translates to a decrement of one in the backward distance. -/
theorem forward (k j : ℕ) (h : j < k) :
    (F (2*k-2*j):ℝ) - F (2*k-(2*j+1)) = 4^(k-j+1)-2 := by
  let m := k-j-1
  have a : 2*k-2*j=2*m+2 := by unfold m; omega
  have b : 2*k-(2*j+1)=2*m+1 := by unfold m; omega
  rw [a,b,show k-j+1=m+2 by unfold m; omega]
  have g : (F (2*m+2):ℝ) - F (2*m+1) + 2 = 4^(m+2) := by exact_mod_cast growth m
  linarith only [g]

#print axioms ends
#print axioms localValue
#print axioms designated
#print axioms first
#print axioms second
#print axioms growth
#print axioms forward
end
end Periodic.PolePower
