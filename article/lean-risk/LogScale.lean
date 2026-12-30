import LogStrip
namespace Periodic.LogScale
noncomputable section
set_option maxHeartbeats 1800000

/-- Keeping r pairs and one optional extra pair before k. -/
theorem cancel {E w v x z q m M P t ρ τ : ℝ}
    (hu : 0 < τ) (hr : 0 ≤ ρ) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (xy : |x-z| ≤ (t+9)*m)
    (loss : |w-v| ≤ 6*q*ρ) (shift : q*m ≤ 4800^2*M)
    (drop : τ*M ≤ 6*P) (energy : E ≤ |w-v| * |x-z|) :
    τ*E ≤ 36*(t+9)*4800^2*ρ*P := by
  have j := energy.trans (mul_le_mul loss xy (abs_nonneg _) (by positivity))
  calc
    τ*E ≤ τ*(6*q*ρ*((t+9)*m)) := mul_le_mul_of_nonneg_left j hu.le
    _ = 6*(t+9)*ρ*(τ*(q*m)) := by ring
    _ ≤ 6*(t+9)*ρ*(τ*(4800^2*M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left shift hu.le) (by positivity)
    _ = 6*(t+9)*4800^2*ρ*(τ*M) := by ring
    _ ≤ 6*(t+9)*4800^2*ρ*(6*P) := mul_le_mul_of_nonneg_left drop (by positivity)
    _ = _ := by ring

theorem bootstrap {μ p E s P : ℝ} (hp : 0 < p) (hs : 0 < s) (hP : 0 < P)
    (lower : 0.999*s*P ≤ p) (small : 10^12*E ≤ s*P) (cubic : p*μ^3 ≤ 8*E) :
    μ < 0.001 := by
  by_contra! a
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.001) a 3) hp.le
  linarith only [w,small,cubic,lower,mul_pos hs hP]

theorem endpoint {a b A B E P : ℝ}
    (p : 0 < P) (x : 0 ≤ a) (y : 0 ≤ b)
    (a1 : P*a^3 ≤ 8*A) (b1 : P*b^3 ≤ 8*B) (e : A+B ≤ E) :
    P*(a+b)^3 ≤ 32*E := by
  have q : (a+b)^3 ≤ 4*(a^3+b^3) := by
    nlinarith only [mul_nonneg (add_nonneg x y) (sq_nonneg (a-b))]
  linarith only [mul_le_mul_of_nonneg_left q p.le,a1,b1,e]

theorem price {P τ E v : ℝ} (hp : 0 < P) (ht : 0 < τ)
    (small : 8192*E ≤ 3*τ^3*P) (d : P*v^3 ≤ 32*E) : v < τ/4 := by
  by_contra! h
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ τ/4) h 3) hp.le
  linarith only [small,d,k,mul_pos hp (pow_pos ht 3)]

theorem perturbed {w v e f : ℝ} (u : -1/2 ≤ w ∧ w ≤ 1/2)
    (z : -1/2 ≤ v ∧ v ≤ 1/2) (he : 0 ≤ e ∧ e ≤ 1/2) (hf : 0 ≤ f ∧ f ≤ 1/2) :
    |(w+e)-(v+f)| ≤ 3/2 := by
  rw [abs_le]
  constructor <;> linarith

#print axioms cancel
#print axioms bootstrap
#print axioms endpoint
#print axioms price
#print axioms perturbed
end
end Periodic.LogScale
