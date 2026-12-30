import QuarticRows
namespace Periodic.QuarticCutoff
open QuarticMass
noncomputable section
set_option maxHeartbeats 1350000
variable {i j n : ℕ}

def q := 4*d/3
def lowCost := 65^4*(1/d)^10*q^65
def highCost := 3^10*(4/9:ℝ)^65

theorem decays (hn : 65 ≤ n) : (n:ℝ)^4*q^n ≤ 65^4*q^65 := by
  have hq : 0 < q := by norm_num [q,d]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    have hn : (65:ℝ) ≤ n := by exact_mod_cast h
    have h1 : (n:ℝ)+1 ≤ 66/65*n := by linarith
    have h2 : (66/65:ℝ)^4*q ≤ 1 := by norm_num [q,d]
    rw [Nat.cast_succ,pow_succ q]
    apply le_trans _ ih
    apply (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h1 4) (by positivity : 0 ≤ q^n*q)).trans
    linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ (n:ℝ)^4*q^n by positivity)]

theorem low (hn : 65 ≤ n) :
    (n:ℝ)^4*d^(n-10) ≤ (3/4:ℝ)^n*lowCost := by
  have hp := d_pos
  have he : d^(n-10)*d^10 = d^n := by
    rw [← pow_add,Nat.sub_add_cancel (show 10 ≤ n by omega)]
  have hf : (3/4:ℝ)^n*q^n = d^n := by rw [← mul_pow]; unfold q; ring
  have hm := mul_le_mul_of_nonneg_left (decays hn) (by positivity : 0 ≤ (3/4:ℝ)^n)
  unfold lowCost
  field_simp
  linarith only [hm,congrArg (fun u : ℝ => (n:ℝ)^4*u) (he.trans hf.symm)]

theorem high (hn : 65 ≤ n) :
    (1/3:ℝ)^(n-10) ≤ (3/4:ℝ)^n*highCost := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 4/9) (by norm_num) hn
  calc
    _ = (1/3:ℝ)^n * 3^10 := by
      rw [show (1/3:ℝ)^n = (1/3:ℝ)^(n-10)*(1/3:ℝ)^10 by
        rw [← pow_add,Nat.sub_add_cancel (show 10 ≤ n by omega)]]
      ring
    _ = (3/4:ℝ)^n * 3^10 * (4/9:ℝ)^n := by
      rw [mul_right_comm _ (3^10:ℝ),← mul_pow]
      ring
    _ ≤ _ := by
      rw [highCost,← mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)

theorem tailA (hw : 65 ≤ i+2*j) (hi : 2 ≤ i) (hj : 4 ≤ j) :
    d^(i-2)*(1/10:ℝ)^(j-4) ≤ (3/4:ℝ)^(i+2*j)*highCost := by
  apply le_trans _ (high hw)
  rw [show i+2*j-10 = i-2+2*(j-4) by omega, pow_add,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ d_pos.le (by norm_num [d]) _)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

theorem tailB (hw : 65 ≤ i+2*j) (hi : i < 2) :
    d^i*(1/10:ℝ)^(j-5) ≤ (3/4:ℝ)^(i+2*j)*highCost := by
  apply le_trans _ (high hw)
  rw [show i+2*j-10 = i+2*(j-5) by omega,pow_add,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ d_pos.le (by norm_num [d]) _)
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)

#print axioms decays
#print axioms low
#print axioms high
#print axioms tailA
#print axioms tailB
end
end Periodic.QuarticCutoff

