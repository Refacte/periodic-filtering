import Budget130

open Filter129.Innovation
namespace Filter130.Blocks

theorem pay {x y p a b : ℝ} (hx : -a < x) (hp : 0 < p)
    (hn : 0 ≤ b-p*a) (h0 : (1-p^2)*(4095/8192) ≤ (b-p*a)^2)
    (he : negpart (y-p*x)^2 ≤ (1-p^2)*(4095/8192)) : -b < y := by
  have h : -(y-p*x) ≤ negpart (y-p*x) := le_max_right _ _
  have h1 : negpart (y-p*x) ≤ b-p*a := by
    by_contra! hh
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < negpart (y-p*x)+(b-p*a) by linarith)]
  linarith [mul_lt_mul_of_pos_left hx hp]

theorem carry {x y p a : ℝ} (ha : 0 ≤ a) (ha2 : a^2 = 4097/8192)
    (hx : -a < x) (hp : 0 < p) (hu : p ≤ 1/4096)
    (he : negpart (y-p*x)^2 ≤ (1-p^2)*(4095/8192)) :
    -a < y := by
  apply pay hx hp _ _ he
  · nlinarith
  · rw [show a-p*a = a*(1-p) by ring,mul_pow,ha2]
    nlinarith [mul_nonneg (show 0 ≤ 1-p by linarith) (sub_nonneg.mpr hu)]

theorem inside {x y p a : ℝ} (ha : 0 ≤ a) (ha2 : a^2 = 4097/8192)
    (hx : -a < x) (hp : 0 < p) (hu : p ≤ 1)
    (he : negpart (y-p*x)^2 ≤ (1-p^2)*(4095/8192)) :
    -1 < y := by
  apply pay hx hp _ _ he
  · have ha1 : a ≤ 1 := by nlinarith
    nlinarith
  · rw [show (1-p*a)^2 = 1-2*p*a+p^2*a^2 by ring,ha2]
    nlinarith [sq_nonneg (p-a)]

theorem arbitrary_blocks (a : ℝ) (ha : 0 < a) (ha2 : a^2 = 4097/8192)
    (x p : ℕ → ℝ) (y u : ℕ → ℕ → ℝ)
    (hx : 0 ≤ x 0)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1/4096)
    (he : ∀ i, negpart (x (i+1)-p i*x i)^2 ≤ (1-(p i)^2)*(4095/8192))
    (hu : ∀ i j, 0 < u i j ∧ u i j ≤ 1)
    (hc : ∀ i j, negpart (y i j-u i j*x i)^2 ≤ (1-(u i j)^2)*(4095/8192)) :
    ∀ i j, -1 < y i j := by
  have h : ∀ i, -a < x i := by
    intro i
    induction i with
    | zero => linarith
    | succ i ih => exact carry ha.le ha2 ih (hp i).1 (hp i).2 (he i)
  exact fun i j => inside ha.le ha2 (h i) (hu i j).1 (hu i j).2 (hc i j)

#print axioms pay
#print axioms carry
#print axioms inside
#print axioms arbitrary_blocks
end Filter130.Blocks
