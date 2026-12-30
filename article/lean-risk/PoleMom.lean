import PoleGram

namespace Periodic.PoleMom
noncomputable section
open Finset
set_option maxHeartbeats 2200000
variable {ι : Type*} [Fintype ι] (c r : ι → ℝ)

def w (a : ℕ) (i : ι) := c i * r i ^ a
def m (a : ℕ) := ∑ i, w c r a i
def R (a : ℕ) := m c r (a-1) / m c r a
def vec (a : ℕ) (i : ι) := Real.sqrt (w c r a i / m c r a)

variable {c r} (hc : ∀ i, 0 ≤ c i) (hr : ∀ i, 0 ≤ r i)
    (hm : ∀ a, 0 < m c r a)

omit [Fintype ι] in
include hc hr in
theorem nonneg (a : ℕ) (i : ι) : 0 ≤ w c r a i :=
  mul_nonneg (hc i) (pow_nonneg (hr i) a)

include hc hr hm in
theorem unit (a : ℕ) : ∑ i, vec c r a i * vec c r a i = 1 := by
  simp only [vec,← sq,Real.sq_sqrt (div_nonneg (nonneg hc hr a _) (hm a).le)]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (hm a).ne'

include hc hr in
theorem anti (a b : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hm : ∀ a, 0 < m c r a) : R c r b ≤ R c r a := by
  induction b,hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    refine le_trans ?_ ih
    unfold R
    rw [Nat.add_sub_cancel]
    apply (div_le_div_iff₀ (hm _) (hm _)).mpr
    rw [← sq]
    unfold m
    refine sum_sq_le_sum_mul_sum_of_sq_eq_mul univ (fun i _ => nonneg hc hr _ i)
      (fun i _ => nonneg hc hr _ i) ?_
    intro i _
    unfold w
    have e : r i ^ (b-1) * r i ^ (b+1) = r i ^ b * r i ^ b := by
      rw [← pow_add,← pow_add, show b-1+(b+1) = b+b by omega]
    rw [mul_pow,mul_mul_mul_comm,e,sq, sq]

include hc hr hm in
theorem cross (a b d : ℕ) (hab : a < b)
    (hR : R c r b ≤ (1/16:ℝ)^d * R c r (a+1)) :
    ‖∑ i, vec c r a i * vec c r b i‖ ≤ (1/4:ℝ)^d := by
  have hx : (∑ i, vec c r a i * vec c r b i)^2 ≤
      (∑ i, w c r (a+1) i / m c r a) * ∑ i, w c r (b-1) i / m c r b := by
    refine sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (fun i _ => div_nonneg (nonneg hc hr _ i) (hm _).le)
      (fun i _ => div_nonneg (nonneg hc hr _ i) (hm _).le) ?_
    intro i _
    rw [mul_pow,vec,vec,Real.sq_sqrt (div_nonneg (nonneg hc hr _ i) (hm _).le),
      Real.sq_sqrt (div_nonneg (nonneg hc hr _ i) (hm _).le), div_mul_div_comm, div_mul_div_comm]
    unfold w
    rw [mul_mul_mul_comm (c i) (r i ^ a),mul_mul_mul_comm (c i) (r i ^ (a+1)),
      ← pow_add,← pow_add,show a+1+(b-1)=a+b by omega]
  simp only [div_eq_mul_inv,← sum_mul] at hx
  rw [← div_eq_mul_inv, ← div_eq_mul_inv (∑ i, w c r (b-1) i)] at hx
  change _ ≤ m c r (a+1) / m c r a * R c r b at hx
  rw [Real.norm_eq_abs,← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,
    ← pow_mul,mul_comm d, pow_mul,show ((1/4:ℝ)^2) = 1/16 by norm_num]
  refine hx.trans ((mul_le_mul_of_nonneg_left hR
    (div_nonneg (hm _).le (hm _).le)).trans (le_of_eq ?_))
  unfold R
  rw [Nat.add_sub_cancel, mul_left_comm,div_mul_div_comm,mul_comm (m c r (a+1)) (m c r a),
    div_self (mul_pos (hm _) (hm _)).ne',mul_one]

#print axioms nonneg
#print axioms unit
#print axioms anti
#print axioms cross
end
end Periodic.PoleMom
