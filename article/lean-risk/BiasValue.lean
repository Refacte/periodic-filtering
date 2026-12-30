import BiasSolve
import BiasUnique
import BiasEnergy
namespace Periodic.BiasValue
open Finset
noncomputable section
set_option maxHeartbeats 1700000
variable {n : ℕ} {p q t : ℝ} {a b c : ℕ → ℝ}
open BiasPrior BiasMinimax BiasShoot BiasSolve BiasUnique BiasEnergy

theorem variational (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1)
    (ha : law n a) (h0 : b 0 = 0) (hn : b (n+1) = 1) (h : balance n p q a b)
    (hr : ∀ j ≤ n, risk p q b j = t) :
    p*q-t = (p*q)^2 * energy n p q a ∧
      ∀ c, law n c → energy n p q a ≤ energy n p q c := by
  have he := identity hp hq hs ha h0 hn h
  rw [average_equal ha hr] at he
  refine ⟨by linarith only [he],?_⟩
  intro c hc
  obtain ⟨d,hd₀,hd₁,hcd⟩ := posterior hp hq hc
  have e := excess hd₀ hd₁ hcd b
  rw [average_equal hc hr,identity hp hq hs hc hd₀ hd₁ hcd] at e
  have g : 0 ≤ avg n c (gap p q d b) := by
    apply sum_nonneg
    intro j hj
    apply mul_nonneg (hc.1 j (Nat.le_of_lt_succ (mem_range.mp hj)))
    unfold gap
    positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p*q)^2)
  linarith only [he,e,g]

theorem energy_to_floor (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1)
    (ha : law n a) (he : p*q-t = (p*q)^2 * energy n p q a) :
    BayesFloor n p q t a := by
  obtain ⟨d,hd₀,hd₁,had⟩ := posterior hp hq ha
  intro c
  rw [excess hd₀ hd₁ had c,identity hp hq hs ha hd₀ hd₁ had,← he,sub_sub_cancel]
  apply le_add_of_nonneg_right
  apply sum_nonneg
  intro j hj
  apply mul_nonneg (ha.1 j (Nat.le_of_lt_succ (mem_range.mp hj)))
  unfold gap
  positivity

/-- The finite game with n+1 states, including the singleton n = 0. -/
theorem finite_game (hp : 0 < p) (hq : 0 < q) (hs : p+q = 1) (n : ℕ) :
    ∃ t, 0 ≤ t ∧ t < p*q ∧ q*(step p q t n)^2 = t ∧
    (∀ j ≤ n, risk p q (step p q t) j = t) ∧
    IsLeast (achievable n p q) t ∧
    (∀ c, (∀ j ≤ n, risk p q c j ≤ t) → ∀ j ≤ n+1, c j = step p q t j) ∧
    ∃ a, law n a ∧ (∀ j ≤ n, 0 < a j) ∧ balance n p q a (step p q t) ∧
      BayesFloor n p q t a ∧
      (∀ c, law n c → BayesFloor n p q t c → ∀ j ≤ n, c j = a j) ∧
      p*q-t = (p*q)^2 * energy n p q a ∧
      (∀ c, law n c → energy n p q a ≤ energy n p q c) ∧
      (∀ c, law n c → energy n p q c = energy n p q a → ∀ j ≤ n, c j = a j) := by
  obtain ⟨t,hz,ht,z,hr,hm,hu,_⟩ := minimax hp hq hs n
  obtain ⟨hi,hn,_⟩ := valid hp hq hs ht.le z
  obtain ⟨a,ha,hw,h,hl,huniq⟩ := unique_prior hp hq hi rfl hn hr
  obtain ⟨he,hmin⟩ := variational hp hq hs ha rfl hn h hr
  refine ⟨t,hz,ht,z,hr,hm,hu,a,ha,hw,h,hl,huniq,he,hmin,?_⟩
  intro c hc e
  exact huniq c hc (energy_to_floor hp hq hs hc (by rw [e]; exact he))

#print axioms variational
#print axioms energy_to_floor
#print axioms finite_game
end
end Periodic.BiasValue
