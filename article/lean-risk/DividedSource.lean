import DividedWeights
namespace Periodic.DividedSource
noncomputable section
open Finset
set_option maxHeartbeats 1800000

open Periodic.DividedSlot Periodic.DividedWeights

def site (a : Index) (k : ℕ) : Index := (a.1 + 2*k, a.2-1-k)

def shell (a b : Index) : ℝ :=
  ∑ k ∈ range a.2, if b = site a k then 2*(-1:ℝ)^k else 0

theorem degree (a : Index) (k : ℕ) (hk : k < a.2) : wt (site a k) + 2 = wt a := by
  simp only [wt,site]
  omega

theorem cutoff (a b : Index) (h : wt b + 2 ≠ wt a) : shell a b = 0 := by
  refine sum_eq_zero (fun k hk => if_neg ?_)
  intro e
  exact h (e ▸ degree a k (mem_range.mp hk))

theorem ratio {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/7) (n : ℕ) :
    ((n:ℝ)+2)*r^n ≤ (32/9)*(3/4:ℝ)^(n+2) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ r,show n+1+2=n+2+1 by omega,pow_succ]
    have h : ((n:ℝ)+1+2)*r ≤ ((n:ℝ)+2)*(3/4) := by
      nlinarith [Nat.cast_nonneg (α:=ℝ) n]
    have e := mul_le_mul_of_nonneg_right h (pow_nonneg hr n)
    nlinarith only [e,ih]

theorem factor {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1/7) (a : Index) (ha : 0 < a.2) :
    (a.2:ℝ) * (2*r^(wt a-2)) ≤ (32/9)*rad (3/4) a := by
  have h : wt a - 2 + 2 = wt a := by unfold wt; omega
  have e := ratio hr hr' (wt a - 2)
  rw [h] at e
  apply le_trans _ e
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  exact_mod_cast (show a.2*2 ≤ wt a-2+2 by unfold wt; omega)

#print axioms degree
#print axioms cutoff
#print axioms ratio
#print axioms factor
end
end Periodic.DividedSource
