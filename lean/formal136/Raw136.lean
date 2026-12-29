import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Filter136.Raw
noncomputable section
set_option maxHeartbeats 1600000

theorem odd_charge (d D t i : ℝ) (hd : 0 ≤ d) (hD : 0 < D)
    (hi : 4001 ≤ i) (ht : 0.999*i*d/2 ≤ t) :
    d/D ≤ 2*t/(0.999*4001*D) := by
  rw [le_div_iff₀ (by positivity)]
  calc
    d / D * (0.999 * 4001 * D) = 0.999 * 4001 * d := by field_simp
    _ ≤ 2*t := by nlinarith

theorem new_high_step (p h v : ℝ) (hp : p < 1 / 10^14)
    (hh : h ≤ 1/1000) (hv : v ≤ p + 0.96*h) : v < 1/1000 := by
  linarith

theorem binomial_charge (n : ℕ) (hn : 1 ≤ n) :
    (1/(n:ℝ)+1)^n ≤ 3 := by
  have h : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  have ni : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
  calc
    (1/(n:ℝ)+1)^n ≤ (Real.exp (1/(n:ℝ)))^n :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ ≤ 3 := by rw [← Real.exp_nat_mul, ni]; exact Real.exp_one_lt_three.le

-- x = 1.155^2 / (1.239^2 M). Compare the squared powers, including the floor.
theorem degree_floor (x : ℝ) (hx : 0 ≤ x) (n m : ℕ) (hn : 1 ≤ n)
    (hm : n ≤ m) (ht : x*m ≤ 0.511^2) :
    (x*m)^m ≤ (x*n)^n := by
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih =>
    have hi1 : 1 ≤ i := hn.trans hi
    have posi : (0:ℝ) < i := by exact_mod_cast hi1
    rw [Nat.cast_succ] at ht ⊢
    have hi2 : x*i ≤ 0.511^2 := by linarith
    have eq : x*((i:ℝ)+1) = (1/(i:ℝ)+1)*(x*i) := by
      field_simp
      ring
    have step : (x*((i:ℝ)+1))^i ≤ 3*(x*i)^i := by
      rw [eq, mul_pow]
      exact mul_le_mul_of_nonneg_right (binomial_charge i hi1) (by positivity)
    have last : 3*(x*((i:ℝ)+1)) ≤ 1 := by linarith
    calc
      (x*((i:ℝ)+1))^(i+1) ≤ 3*(x*i)^i*(x*((i:ℝ)+1)) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right step (by positivity)
      _ = 3*(x*((i:ℝ)+1))*(x*i)^i := by ring
      _ ≤ 1*(x*i)^i := mul_le_mul_of_nonneg_right last (by positivity)
      _ ≤ (x*n)^n := by rw [one_mul]; exact ih hi2

theorem floor_radius :
    (1.155:ℝ)^2*4003 < 0.511^2*1.239^2*21000 ∧
    (0.511:ℝ)^2 * 3 < 1 := by norm_num

def validRow (k a b g C : ℝ) : Prop :=
  let M := max 21000 (a*k)
  let L := max 4003 (b*k+1)
  21000 ≤ M ∧ M ≤ 100*k ∧ L < 0.31*M ∧
  1.155^2*(b*k+1) < g^2*1.239^2*M ∧
  1.155^2*L < 0.511^2*1.239^2*M ∧
  300*(M+1) < C*k ∧ M < 26*(4*k-34)

theorem rows (k : ℝ) (h : 270 ≤ k) :
    validRow k 60 18 0.511 23400 ∧ validRow k 80 12 0.362 24010 ∧
    validRow k 100 10 0.295 30010 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [validRow, max_def] <;>
    split <;> split <;> (repeat' apply And.intro) <;> linarith

theorem table :
    (0:ℝ) < 23400*0.511^18 ∧ 23400*(0.511:ℝ)^18 < 0.15 ∧
    (0:ℝ) < 24010*0.362^12 ∧ 24010*(0.362:ℝ)^12 < 0.15 ∧
    (0:ℝ) < 30010*0.295^10 ∧ 30010*(0.295:ℝ)^10 < 0.15 := by norm_num

def price (k : ℕ) : ℝ := 27*10^15*((k:ℝ)+1)^34/24^33

theorem price_step (k : ℕ) (hk : 270 ≤ k) : price (k+1) ≤ 2*price k := by
  have hn : (270:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  have h : ((k:ℝ)+1)+1 ≤ 1.004*((k:ℝ)+1) := by linarith
  have h1 := pow_le_pow_left₀ (by positivity) h 34
  rw [mul_pow] at h1
  have h2 : (1.004:ℝ)^34 ≤ 2 := by norm_num
  have step := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  unfold price
  rw [Nat.cast_add, Nat.cast_one]
  linarith

theorem price_bound (k : ℕ) (hk : 270 ≤ k) : price k < 2^k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show 270 = (90:ℕ)*3 by rfl, pow_mul]
    norm_num [price]
  | succ i hi ih =>
    rw [pow_succ]
    exact lt_of_le_of_lt (price_step i hi) (by linarith)

theorem compressed (k : ℕ) (hk : 270 ≤ k) (M t : ℝ) (hm : 21000 ≤ M)
    (hM : M ≤ 100*k) (ht : 0 < t) (hu : t < 0.15) :
    27*10^15*((k:ℝ)+1)*(M/2450)^33 * t^k < (0.30:ℝ)^k := by
  have r : M/2450 ≤ ((k:ℝ)+1)/24 := by
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) r 33)
    (show 0 ≤ 27*10^15*((k:ℝ)+1) by positivity)
  have h1 : 27*10^15*((k:ℝ)+1)*(M/2450)^33 < 2^k := by
    apply lt_of_le_of_lt _ (price_bound k hk)
    unfold price
    convert h using 1
    ring
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith) k

#print axioms odd_charge
#print axioms new_high_step
#print axioms binomial_charge
#print axioms degree_floor
#print axioms floor_radius
#print axioms rows
#print axioms table
#print axioms price_step
#print axioms price_bound
#print axioms compressed
end
end Filter136.Raw
