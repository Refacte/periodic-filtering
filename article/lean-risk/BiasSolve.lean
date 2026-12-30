import BiasMinimax
import BiasShoot
namespace Periodic.BiasSolve
open Finset
noncomputable section
set_option maxHeartbeats 1700000
variable {n : ℕ} {p q t : ℝ} {a b c : ℕ → ℝ}
open BiasPrior BiasMinimax BiasShoot

theorem valid (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (ht : t ≤ p*q)
    (z : q*(step p q t n)^2 = t) :
    inside n (step p q t) ∧ step p q t (n+1) = 1 ∧
    ∀ j ≤ n, risk p q (step p q t) j = t := by
  have hw := below hp hq hs ht z
  refine ⟨fun j hj => ⟨positive hp hq hs ht j,hw (j+1) hj⟩,?_,?_⟩
  · rw [step,z,sub_self,zero_div,Real.sqrt_zero,sub_zero]
  intro j hj
  have hrad : 0 ≤ (t - q*(step p q t j)^2)/p := by
    rcases hj.eq_or_lt with rfl|h
    · rw [z,sub_self,zero_div]
    · have v := hw (j+1) h
      rw [step] at v
      exact (Real.sqrt_pos.mp (by linarith only [v])).le
  unfold risk
  rw [step,sub_sub_cancel,Real.sq_sqrt hrad,mul_div_cancel₀ _ hp.ne']
  ring

theorem unique_terminal (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1)
    {u : ℝ} (ht : t ≤ p*q) (hu : u ≤ p*q)
    (z : q*(step p q t n)^2 = t) (w : q*(step p q u n)^2 = u) : t = u := by
  obtain ⟨hi,hn,hr⟩ := valid hp hq hs ht z
  obtain ⟨hi',hn',hr'⟩ := valid hp hq hs hu w
  exact (certificate hp hq hi rfl hn hr).1.unique (certificate hp hq hi' rfl hn' hr').1

theorem increases (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1)
    {u : ℝ} (ht : t ≤ p*q) (hu : u ≤ p*q)
    (z : q*(step p q t n)^2 = t) (w : q*(step p q u (n+1))^2 = u) : t < u := by
  obtain ⟨hi,hn,hr⟩ := valid hp hq hs ht z
  obtain ⟨hi',_,hr'⟩ := valid hp hq hs hu w
  by_contra! h
  have hle : ∀ j ≤ n, risk p q (step p q u) j ≤ t :=
    fun j hj => (hr' j (Nat.le_succ_of_le hj)).le.trans h
  have he := (certificate hp hq hi rfl hn hr).2.1 (step p q u) hle (n+1) le_rfl
  exact (hi' n (Nat.lt_succ_self _)).2.ne (he.trans hn)

theorem minimax (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (n : ℕ) :
    ∃ t, 0 ≤ t ∧ t < p*q ∧ q*(step p q t n)^2 = t ∧
    (∀ j ≤ n, risk p q (step p q t) j = t) ∧
    IsLeast (achievable n p q) t ∧
    (∀ c, (∀ j ≤ n, risk p q c j ≤ t) → ∀ j ≤ n+1, c j = step p q t j) ∧
    ∃ a, law n a ∧ (∀ j ≤ n, 0 < a j) ∧ balance n p q a (step p q t) ∧
      BayesFloor n p q t a := by
  obtain ⟨t,hz,ht,z⟩ := terminal hp hq hs n
  obtain ⟨hi,hn,hr⟩ := valid hp hq hs ht.le z
  exact ⟨t,hz,ht,z,hr,certificate hp hq hi rfl hn hr⟩

#print axioms valid
#print axioms unique_terminal
#print axioms increases
#print axioms minimax
end
end Periodic.BiasSolve
