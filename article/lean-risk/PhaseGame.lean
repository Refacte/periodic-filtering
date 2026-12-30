import BiasSolve
import PhaseAngle
namespace Periodic.PhaseGame
open Finset Real BiasPrior BiasShoot BiasSolve BiasMinimax PhaseAngle
noncomputable section
set_option maxHeartbeats 1700000
variable {p q s t x y : ℝ} {n : ℕ} {b : ℕ → ℝ}

/-- Two adjacent risk inequalities already give the lower bound, regardless of bias. -/
theorem two (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (f : risk p q b 0 ≤ t) (g : risk p q b 1 ≤ t) : p*q/2 ≤ t := by
  unfold risk at f g
  have h : 0 ≤ p*q*(b 1-1/2)^2 := by positivity
  have l : 0 ≤ q^2 * (b 0)^2 := by positivity
  have r : 0 ≤ p^2 * (1-b (1+1))^2 := by positivity
  linarith only [h,l,r,mul_le_mul_of_nonneg_left f hq.le, mul_le_mul_of_nonneg_left g hp.le,
    congrArg (fun d => t*d) hpq]

theorem uniform (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hx : 0 ≤ x) (hy : y ≤ 1)
    (e : q*x^2+p*(1-y)^2=t) (lo : p*q/2 ≤ t) (hi : t ≤ p*q) :
    p*q/2 ≤ den p q (x-p) (y-p) ∧
    p*q/2 ≤ 2*p*q-p*((x-p)+(y-p)) ∧
    p*q/2 ≤ 2*p*q+q*((x-p)+(y-p)) := by
  have lx : x^2 ≤ p := by
    apply le_of_mul_le_mul_left _ hq
    nlinarith only [hi,e,mul_nonneg hq.le (sq_nonneg x),mul_nonneg hp.le (sq_nonneg (1-y))]
  have ly : (1-y)^2 ≤ q := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hi,e,mul_nonneg hq.le (sq_nonneg x)]
  have ux : q/2 ≤ 1-x := by nlinarith [sq_nonneg (1-x)]
  have uy : p/2 ≤ y := by nlinarith [sq_nonneg y]
  have l : 0 ≤ y := by linarith
  have r : x ≤ 1 := by linarith
  have h : den p q (x-p) (y-p) = q*x+p*(1-y) := by
    unfold den
    linear_combination ((y-x)/2+p)*hpq
  refine ⟨?_,?_,?_⟩
  · rw [h]
    linarith only [lo,e,mul_le_mul_of_nonneg_left (show x^2 ≤ x by nlinarith) hq.le,
      mul_le_mul_of_nonneg_left (show (1-y)^2 ≤ 1-y by nlinarith) hp.le]
  · have ha : 2*p*q-p*((x-p)+(y-p)) = p*((1-x)+(1-y)) := by
      linear_combination 2*p*hpq
    rw [ha]
    nlinarith only [mul_le_mul_of_nonneg_left (show q/2 ≤ (1-x)+(1-y) by linarith) hp.le]
  · nlinarith only [mul_le_mul_of_nonneg_left (show p/2 ≤ x+y by linarith) hq.le]

def centered (p : ℝ) (b : ℕ → ℝ) (i : ℕ) := b i-p

def chain (n : ℕ) (p q s : ℝ) (u : ℕ → ℝ) :=
  u 0 = -p ∧ u (n+1) = q ∧
  (∀ i < n+1, 2*p*q*(u (i+1)-u i) = s^2+q*(u i)^2+p*(u (i+1))^2) ∧
  (∀ i < n+1, p*q/2 ≤ den p q (u i) (u (i+1)) ∧
    p*q/2 ≤ 2*p*q-p*(u i+u (i+1)) ∧ p*q/2 ≤ 2*p*q+q*(u i+u (i+1)))

theorem from_game (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hn : 0 < n) (ht : t < p*q) (z : q*(step p q t n)^2 = t) :
    chain n p q (√(p*q-t)) (centered p (step p q t)) := by
  obtain ⟨hi,hw,h⟩ := valid hp hq hpq ht.le z
  have hl := two hp hq hpq (h 0 (Nat.zero_le _)).le (h 1 hn).le
  refine ⟨by simp [centered,step],by unfold centered; rw [hw]; linarith,?_,?_⟩
  · intro i hlt
    apply PhaseCell.center hpq
    have e := h i (Nat.le_of_lt_succ hlt)
    unfold risk at e
    unfold centered
    rw [add_sub_cancel, show q-(step p q t (i+1)-p)=1-step p q t (i+1) by linarith only [hpq],
        Real.sq_sqrt (sub_nonneg.mpr ht.le)]
    linarith only [e]
  · intro i hlt
    have le := Nat.le_of_lt_succ hlt
    have hx : 0 ≤ step p q t i := by
      cases i with
      | zero => exact le_rfl
      | succ i => exact (hi i le).1.le
    have hy : step p q t (i+1) ≤ 1 := by
      rcases le.eq_or_lt with rfl|h'
      · exact hw.le
      · exact (hi i h').2.le
    exact uniform hp hq hpq hx hy (h i le) hl ht.le

theorem phase (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    {u : ℕ → ℝ} (hs : 0 < s) (hc : chain n p q s u) (C D : ℝ) :
    π*C/s = ((n:ℝ)+1) + (∑ i ∈ range (n+1), excess p q s C D (u i) (u (i+1))) +
      C*((arctan (s/p)+arctan (s/q))/s) - D*log ((s^2+q^2)/(s^2+p^2)) := by
  obtain ⟨h0,h1,e,a⟩ := hc
  have hpos : 0 < p*q/2 := by positivity
  simpa only [Nat.cast_add, Nat.cast_one] using compensated hp hq hpq hs h0 h1
    (fun i hi => hpos.trans_le (a i hi).1) e C D

/-- The finite minimax value supplies a centered chain at every bias when
there are at least two states. The paper's length is n+2 here. -/
theorem exists_exact (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hn : 0 < n) :
    ∃ t, IsLeast (achievable n p q) t ∧ p*q/2 ≤ t ∧ t < p*q ∧
    chain n p q (√(p*q-t)) (centered p (step p q t)) := by
  obtain ⟨t,_,ht,z,h,hm,_⟩ := minimax hp hq hpq n
  exact ⟨t,hm,two hp hq hpq (h 0 (Nat.zero_le _)).le (h 1 hn).le,ht,from_game hp hq hpq hn ht z⟩

#print axioms two
#print axioms uniform
#print axioms from_game
#print axioms phase
#print axioms exists_exact
end
end Periodic.PhaseGame
