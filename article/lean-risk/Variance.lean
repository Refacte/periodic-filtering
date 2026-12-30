import Taper

/-!
Uniform summation of the squared cell remainders in Lemma 5.
The coefficient a is the gain times the rate. Take any finite subbank.
Setting the window to zero outside the regular indices hides those indices.
-/
namespace Periodic.Variance
noncomputable section
open Taper
variable {ι : Type*}
set_option maxHeartbeats 900000

def A (s : Finset ι) (a l : ι → ℝ) (w : ℕ → ℝ) (j : ℕ) :=
  w j * ∑ i ∈ s, Taper.pure (a i) (l i) j

def T (s : Finset ι) (a l : ι → ℝ) (w u : ℕ → ℝ) (j : ℕ) :=
  w j * ∑ i ∈ s, Taper.pure (a i) (l i) j * (l i + u j)^2

def loss (s : Finset ι) (a l : ι → ℝ) (w u : ℕ → ℝ) (j : ℕ) :=
  (T s a l w u j)^2 / A s a l w j

/-- Weighted Cauchy–Schwarz in quotient form, including zero total mass. -/
theorem variance (s : Finset ι) (p v : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * v i)^2 / (∑ i ∈ s, p i) ≤ ∑ i ∈ s, p i * (v i)^2 := by
  by_cases hz : (∑ i ∈ s, p i) = 0
  · rw [hz,div_zero]
    exact Finset.sum_nonneg (fun i hi => mul_nonneg (hp i hi) (sq_nonneg _))
  let x := (∑ i ∈ s, p i * v i) / (∑ i ∈ s, p i)
  have h : 0 ≤ (∑ i ∈ s, p i * (v i)^2) -
        2 * x * (∑ i ∈ s, p i * v i) + x^2 * (∑ i ∈ s, p i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_nonneg
    intro i hi
    ring_nf
    nlinarith only [mul_nonneg (hp i hi) (sq_nonneg (v i - x))]
  have eq : x^2 * (∑ i ∈ s, p i) = x * (∑ i ∈ s, p i * v i) := by
    rw [sq,mul_assoc,show x * (∑ i ∈ s, p i) = (∑ i ∈ s, p i * v i) from div_mul_cancel₀ _ hz]
  rw [eq] at h
  rw [sq, mul_div_right_comm]
  change x * (∑ i ∈ s, p i * v i) ≤ _
  linarith

/-- Pointwise variance bound evaluated at the squared rate-plus-cutoff terms. -/
theorem comparison (s : Finset ι) (a l : ι → ℝ) (w u : ℕ → ℝ) (j : ℕ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hw : 0 ≤ w j) :
    loss s a l w u j ≤ ∑ i ∈ s, w j * Taper.pure (a i) (l i) j * (l i + u j)^4 := by
  let p := fun i => w j * Taper.pure (a i) (l i) j
  have hp (i) (hi : i ∈ s) : 0 ≤ p i :=
    mul_nonneg hw (mul_nonneg (ha i hi) (Real.exp_nonneg _))
  have e := variance s p (fun i => (l i + u j)^2) hp
  simp only [p, ← pow_mul, Nat.reduceMul] at e
  rw [loss,T,A,Finset.mul_sum,Finset.mul_sum]
  simpa only [mul_assoc] using e

theorem fourth (x y : ℝ) : (x+y)^4 ≤ 8 * (x^4+y^4) := by
  have h : 0 ≤ (x-y)^2 * ((x-y)^2 + 6*(x+y)^2) := by positivity
  linarith only [h]

/-- The offset n+k leaves an exponential of length k−1 to absorb the rate. -/
theorem discount {l k : ℝ} (hl : 0 < l) (hk : 2 ≤ k) :
    Real.exp (-(l*(k-1))) * l^4 ≤ 384/k^4 := by
  have hkp : 0 < k := by linarith
  have h := Real.pow_div_factorial_le_exp (l*(k/2)) (by positivity) 4
  norm_num [Nat.factorial] at h
  have m : l*(k/2) ≤ l*(k-1) := mul_le_mul_of_nonneg_left (by linarith) hl.le
  have e := h.trans (Real.exp_le_exp.mpr m)
  rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith only [e]

theorem weighted_discount {w u l k : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hu : w * u^4 ≤ 35/k^4) (hl : 0 < l) (hk : 2 ≤ k) :
    w * Real.exp (-(l*(k-1))) * (l+u)^4 ≤ 3352/k^4 := by
  let b := Real.exp (-(l*(k-1)))
  have hb : 0 ≤ b := Real.exp_nonneg _
  have hb' : b ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hl.le (by linarith)))
  have h1 : w * (b*l^4) ≤ 384/k^4 :=
    (mul_le_of_le_one_left (by positivity) hw').trans (discount hl hk)
  have h2 : b * (w*u^4) ≤ 35/k^4 :=
    (mul_le_of_le_one_left (by positivity) hb').trans hu
  change w*b*(l+u)^4 ≤ _
  have h3 : 3352/k^4 = 8*(384/k^4+35/k^4) := by ring
  rw [h3]
  exact (mul_le_mul_of_nonneg_left (fourth l u) (mul_nonneg hw hb)).trans
    (by linarith only [h1,h2])

theorem term {w u a l : ℝ} {k : ℕ} (n : ℕ) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hu : w * u^4 ≤ 35/(k:ℝ)^4) (ha : 0 ≤ a) (hl : 0 < l) (hk : 2 ≤ k) :
    w * Taper.pure a l (n+k) * (l+u)^4 ≤ (3352/(k:ℝ)^4) * gram a l n := by
  have eq : Taper.pure a l (n+k) = Real.exp (-(l*((k:ℝ)-1))) * gram a l n := by
    rw [Taper.pure, gram, Nat.cast_add,
      show -(l*((n:ℝ)+(k:ℝ))) = -(l*((k:ℝ)-1)) + -(l*((n:ℝ)+1)) by ring,Real.exp_add]
    ring
  rw [eq]
  have hg : 0 ≤ gram a l n := mul_nonneg ha (Real.exp_nonneg _)
  have d := weighted_discount hw hw' hu hl (by exact_mod_cast hk)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right d hg)


/-- Uniform bound for arbitrary positive exponential banks, no separation assumption.
    The convention 0/0=0 removes cells whose density is zero. -/
theorem total (s : Finset ι) (a l : ι → ℝ) (w u : ℕ → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) {k : ℕ} (hk : 2 ≤ k)
    (hw : ∀ j ≥ k, 0 ≤ w j ∧ w j ≤ 1)
    (hu : ∀ j ≥ k, w j * (u j)^4 ≤ 35/(k:ℝ)^4) :
    Summable (fun n => loss s a l w u (n+k)) ∧
    (∑' n, loss s a l w u (n+k)) ≤ 3352 * (∑ i ∈ s, scale (a i) (l i)) / (k:ℝ)^4 := by
  let f := fun i n => 3352/(k:ℝ)^4 * gram (a i) (l i) n
  have hs (i : ι) (hi : i ∈ s) : HasSum (f i) (3352/(k:ℝ)^4 * scale (a i) (l i)) :=
    (gram_sum (a i) (hl i hi)).mul_left _
  have he (n : ℕ) : loss s a l w u (n+k) ≤ ∑ i ∈ s, f i n := by
    have h := hw (n+k) (by omega)
    refine (comparison s a l w u (n+k) ha h.1).trans (Finset.sum_le_sum ?_)
    intro i hi
    exact term n h.1 h.2 (hu (n+k) (by omega)) (ha i hi) (hl i hi) hk
  have hn (n : ℕ) : 0 ≤ loss s a l w u (n+k) := by
    apply div_nonneg (sq_nonneg _)
    exact mul_nonneg (hw (n+k) (by omega)).1
      (Finset.sum_nonneg (fun i hi => mul_nonneg (ha i hi) (Real.exp_nonneg _)))
  have hg : ∀ i ∈ s, Summable (f i) := fun i hi => (hs i hi).summable
  have h := summable_sum hg
  have t := Summable.of_nonneg_of_le hn he h
  refine ⟨t, (t.tsum_le_tsum he h).trans ?_⟩
  rw [Summable.tsum_finsetSum hg,mul_div_right_comm,Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl (fun i hi => (hs i hi).tsum_eq))


/-- Weighted square estimate for the first-order expression at a regular site. -/
theorem first (s : Finset ι) (a l : ι → ℝ) (w u : ℕ → ℝ) (j : ℕ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hw : 0 ≤ w j) (hA : 0 < A s a l w j) :
    (w j * ∑ i ∈ s, Taper.pure (a i) (l i) j * (l i + u j))^2 ≤
      A s a l w j * T s a l w u j := by
  let p := fun i => w j * Taper.pure (a i) (l i) j
  have hp (i) (hi : i ∈ s) : 0 ≤ p i :=
    mul_nonneg hw (mul_nonneg (ha i hi) (Real.exp_nonneg _))
  have e := variance s p (fun i => l i + u j) hp
  rw [mul_comm (A s a l w j),← div_le_iff₀ hA,T,A,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  simpa only [p,mul_assoc] using e

/-- Smallness of the expansion parameter for any slow subbank. -/
theorem small (s : Finset ι) (a l : ι → ℝ) (w u : ℕ → ℝ) (j : ℕ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hw : 0 ≤ w j) (hu : 0 ≤ u j)
    {α : ℝ} (hl : ∀ i ∈ s, 0 ≤ l i ∧ l i ≤ α) :
    T s a l w u j ≤ A s a l w j * (α+u j)^2 := by
  rw [T,A,mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ hw
  apply Finset.sum_le_sum
  intro i hi
  have e := add_le_add_left (hl i hi).2 (u j)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha i hi) (Real.exp_nonneg _))
  exact pow_le_pow_left₀ (add_nonneg (hl i hi).1 hu) (by linarith only [e]) 2

/-- Positive integer samples of the bank are bounded by its exact total scale. -/
theorem terminal (s : Finset ι) (a l : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) {N : ℕ} (hN : 1 ≤ N) :
    (∑ i ∈ s, Taper.pure (a i) (l i) N) ≤ ∑ i ∈ s, scale (a i) (l i) := by
  apply Finset.sum_le_sum
  intro i hi
  have hh : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have e : 0 < Real.exp (l i)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (hl i hi))
  have w : Real.exp (l i)-1 ≤ Real.exp (l i * N) := by
    apply le_trans (sub_le_self _ zero_le_one)
    exact Real.exp_le_exp.mpr (le_mul_of_one_le_right (hl i hi).le hh)
  rw [Taper.pure,scale,Real.exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (ha i hi) e w

def recent (k j : ℕ) := 1 - cut (((j:ℝ)-4*k)/k)
def width (k j : ℕ) := min k (5*k-j)
def recip (k j : ℕ) := ((width k j):ℝ)⁻¹

theorem reflect (x : ℝ) : 1 - cut x = cut (1-x) := by
  by_cases h : x ≤ 0
  · rw [before h,after (show 1 ≤ 1-x by linarith),sub_zero]
  by_cases u : 1 ≤ x
  · rw [after u,before (show 1-x ≤ 0 by linarith),sub_self]
  have z : level x = x := by rw [level,max_eq_right (by linarith : 0 ≤ x),min_eq_right (by linarith : x ≤ 1)]
  have zz : level (1-x) = 1-x := by
    rw [level,max_eq_right (by linarith : 0 ≤ 1-x),min_eq_right (by linarith : 1-x ≤ 1)]
  rw [cut,cut,z,zz,septic,septic]
  ring

theorem recent_eq {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    recent k j = cut ((width k j:ℝ)/k) := by
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [recent]
  by_cases a : 5*k ≤ j
  · have a' : 5*(k:ℝ) ≤ j := by exact_mod_cast a
    have eq : width k j = 0 := by unfold width; omega
    have h : (1:ℝ) ≤ ((j:ℝ)-4*k)/k := (le_div_iff₀ hkp).mpr (by linarith)
    rw [eq,Nat.cast_zero,zero_div,after h,before le_rfl,sub_self]
  by_cases b : j ≤ 4*k
  · have b' : (j:ℝ) ≤ 4*k := by exact_mod_cast b
    have eq : width k j = k := by unfold width; omega
    have h : ((j:ℝ)-4*k)/k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hkp.le
    rw [eq,div_self hkp.ne',before h,after le_rfl,sub_zero]
  have eq : width k j = 5*k-j := by unfold width; omega
  rw [eq,reflect,Nat.cast_sub (by omega : j ≤ 5*k),Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  field_simp
  ring

theorem cutoff_price {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    recent k j * (recip k j)^4 ≤ 35/(k:ℝ)^4 := by
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [recent_eq hk,recip]
  by_cases hz : (width k j:ℝ) = 0
  · rw [hz,inv_zero,zero_pow (by decide : 4 ≠ 0),mul_zero]
    positivity
  refine (mul_le_mul_of_nonneg_right (cut_fourth (by positivity :
    0 ≤ (width k j:ℝ)/k)) (by positivity : 0 ≤ ((width k j:ℝ)⁻¹)^4)).trans ?_
  field_simp
  exact le_rfl

theorem finite_bank (s : Finset ι) (a l : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n => loss s a l (recent k) (recip k) (n+k)) ∧
    (∑' n, loss s a l (recent k) (recip k) (n+k)) ≤
      3352 * (∑ i ∈ s, scale (a i) (l i)) / (k:ℝ)^4 := by
  refine total s a l (recent k) (recip k) ha hl hk ?_ (fun j _ => cutoff_price hk j)
  intro j _
  rw [recent_eq hk]
  exact cut_mem _

theorem full_bank (s : Finset ι) (a l : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n => loss s a l (fun _ => 1) (fun _ => (k:ℝ)⁻¹) (n+k)) ∧
    (∑' n, loss s a l (fun _ => 1) (fun _ => (k:ℝ)⁻¹) (n+k)) ≤
      3352 * (∑ i ∈ s, scale (a i) (l i)) / (k:ℝ)^4 := by
  refine total s a l _ _ ha hl hk (fun _ _ => ⟨zero_le_one,le_rfl⟩) ?_
  intro j _
  rw [one_mul,inv_pow,← one_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

#print axioms variance
#print axioms comparison
#print axioms fourth
#print axioms discount
#print axioms weighted_discount
#print axioms term
#print axioms total
#print axioms first
#print axioms small
#print axioms terminal
#print axioms reflect
#print axioms recent_eq
#print axioms cutoff_price
#print axioms finite_bank
#print axioms full_bank
end
end Periodic.Variance
