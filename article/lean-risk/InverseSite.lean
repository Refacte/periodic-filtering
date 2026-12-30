import EvenDepth
namespace Periodic.InverseSite
noncomputable section
set_option maxHeartbeats 2100000

def bit (d : ℕ) : ℝ := 1/2^d

theorem decay {d : ℕ} (hd : 8 ≤ d) : 32*d ≤ (2:ℕ)^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d h ih => rw [pow_succ]; omega

theorem scales {d L : ℕ} (hd : 8 ≤ d) (hl : L ≤ 7*d) :
    0 < bit d ∧ bit d ≤ 1/256 ∧ (L:ℝ) * bit d ≤ 7/32 := by
  have h : 32*(d:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast decay hd
  have a : (8:ℝ) ≤ d := by exact_mod_cast hd
  have b : (L:ℝ) ≤ 7*d := by exact_mod_cast hl
  unfold bit
  rw [← mul_div_assoc]
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith

theorem height {d L : ℕ} (hd : 8 ≤ d) (hl : L ≤ 7*d)
    {x v p : ℝ} (hx : -x ≤ v*p) (hv : 0 ≤ v)
    (hu : v ≤ bit d ^ 2/256) (hp : p ≤ 256 * (L:ℝ)^2) :
    -0.05 ≤ x := by
  have t := (scales hd hl).2.2
  have k := mul_le_mul_of_nonneg_left hp hv
  have j := mul_le_mul_of_nonneg_right hu (show 0 ≤ 256 * (L:ℝ)^2 by positivity)
  have b := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg L) (scales hd hl).1.le) t 2
  linarith only [hx,k,j,b]

theorem incoming {d : ℕ} (hd : 8 ≤ d) {q : ℝ} (hq : q ≤ 4 * bit (4*d+23)) :
    q ≤ 4 * bit d ^4 / 2^23 ∧ q ≤ 1/2400 := by
  have u := (scales hd (show d ≤ 7*d by omega)).2.1
  have v : bit (4*d+23) = bit d ^4 / 2^23 := by
    rw [bit,bit,pow_add,mul_comm 4 d,pow_mul]
    ring
  rw [v] at hq
  have w := pow_le_pow_left₀ (scales hd (show d ≤ 7*d by omega)).1.le u 4
  constructor <;> linarith

theorem small {d : ℕ} (hd : 8 ≤ d) {Z X e : ℝ}
    (hz : Z ≤ bit d ^4 / 2^16) (hx : X^4 ≤ 625 * Z)
    (he : e^4 ≤ 16 * Z) : X ≤ 0.0021 ∧ e ≤ bit d / 8 := by
  have a := scales hd (show d ≤ 7*d by omega)
  have z := pow_le_pow_left₀ a.1.le a.2.1 4
  constructor
  · by_contra! b
    have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.0021) b.le 4
    linarith only [p,hz,hx,z]
  · by_contra! b
    have p := pow_lt_pow_left₀ b (div_nonneg a.1.le (by norm_num)) (by decide : (4:ℕ) ≠ 0)
    linarith only [p,hz,he]

#print axioms decay
#print axioms scales
#print axioms height
#print axioms incoming
#print axioms small
end
end Periodic.InverseSite
