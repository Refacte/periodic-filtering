import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Hat

namespace Periodic.Realization
open Periodic.Taper Periodic.Hat Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*}

def coeff (s : Finset ι) (a l : ι → ℝ) (k : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  Moments.weights (hat (profile s a l)) (fun j => x j + bank s a l k j)

def mode (a l : ℝ) (k : ℕ) := Cap.tap (samples a l k) (hats a l k)

theorem recent_zero (s : Finset ι) (a l : ι → ℝ) (k : ℕ) {j : ℕ} (hj : 5*k+1 ≤ j)
    (hk : 1 ≤ k) : hat (recent s a l k) j = 0 := by
  have h : 5*(k:ℝ)+1 ≤ j := by exact_mod_cast hj
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hz (t : ℝ) (ht : 5*(k:ℝ) ≤ t) : recent s a l k t = 0 := by
    have hu : 1 ≤ (t-4*k)/k := by rw [le_div_iff₀ hp];linarith
    rw [recent,after hu,sub_self,zero_mul]
  rw [hat,if_neg (show j ≠ 0 by omega),mass]
  calc
    _ = ∫ _ : ℝ in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      dsimp only
      rw [hz _ (show 5*(k:ℝ) ≤ j-1+t by linarith [ht.1]),
        hz _ (show 5*(k:ℝ) ≤ j+t by linarith [ht.1])]
      ring
    _ = 0 := by simp

theorem coeff_post (s : Finset ι) (a l : ι → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {x : ℕ → ℝ} (hx : ∀ j ≥ 5*k, x j = 0) {j : ℕ} (hj : 5*k+1 ≤ j) :
    coeff s a l k x j = ∑ i ∈ s, mode (a i) (l i) k j := by
  unfold coeff mode
  rw [← weights_sum, Moments.weights, Moments.weights, split_hats s a l hk j, recent_zero s a l k hj hk]
  rw [hx j (by omega), hx (j-1) (by omega), hx (j+1) (by omega)]
  ring

theorem mode_exp (a l : ℝ) {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : 5*k+3 ≤ j) (n : ℕ) :
    mode a l k (j+n) = mode a l k j * Real.exp (-l)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,show mode a l k (j+n+1) = Real.exp (-l)*mode a l k (j+n)
      from tail_geometric hk a l (j+n) (by omega),ih,pow_succ]
    ring

theorem coeff_tail (s : Finset ι) (a l : ι → ℝ) {k : ℕ} (hk : 1 ≤ k)
    {x : ℕ → ℝ} (hx : ∀ j ≥ 5*k, x j = 0) {j : ℕ} (hj : 5*k+3 ≤ j) (n : ℕ) :
    coeff s a l k x (j+n) = ∑ i ∈ s, mode (a i) (l i) k j * Real.exp (-(l i))^n := by
  rw [coeff_post s a l hk hx (by omega : 5*k+1 ≤ j+n)]
  exact Finset.sum_congr rfl (fun _ _ => mode_exp _ _ hk hj n)

/-- Absolute convergence of the weighted coefficients is uniform in summation order. -/
theorem weighted_step (u : ℝ) {l : ℝ} (hl : 0 < l) (N : ℕ) :
    Summable (fun n : ℕ => (1+((N:ℝ)+n)^2)*(u*Real.exp (-l)^n)) := by
  have he : ‖Real.exp (-l)‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_zero,Real.exp_lt_exp]; linarith
  have h0 := (hasSum_geometric_of_norm_lt_one he).summable.mul_left ((1+(N:ℝ)^2)*u)
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 he).mul_left (2*(N:ℝ)*u)
  have h2 := (summable_pow_mul_geometric_of_norm_lt_one 2 he).mul_left u
  apply ((h0.add h1).add h2).congr
  intro n
  dsimp only
  ring

theorem weighted_coeff (s : Finset ι) (a l : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i)
    {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℝ} (hx : ∀ j ≥ 5*k, x j = 0) :
    Summable (fun j : ℕ => (1+(j:ℝ)^2)*|coeff s a l k x j|) := by
  let N := 5*k+3
  rw [← summable_nat_add_iff N]
  have h : Summable (fun n : ℕ => ∑ i ∈ s,
      (1+((N:ℝ)+n)^2)*(mode (a i) (l i) k N * Real.exp (-(l i))^n)) :=
    summable_sum (fun i hi => weighted_step _ (hl i hi) N)
  apply h.abs.congr
  intro n
  rw [Nat.add_comm n N,Nat.cast_add N n,← Finset.mul_sum,coeff_tail s a l hk hx (le_refl N),
    abs_mul,abs_of_nonneg (show 0 ≤ 1+((N:ℝ)+n)^2 by positivity)]

theorem finite_prefix {x : ℕ → ℝ} {N : ℕ} (hx : ∀ j ≥ N, x j = 0) :
    Summable x ∧ Summable (Moments.first x) := by
  constructor <;> rw [← summable_nat_add_iff N]
  · exact summable_zero.congr (fun j => (hx _ (by omega)).symm)
  · exact summable_zero.congr (fun j => by rw [Moments.first,hx (j+N) (by omega),mul_zero])

theorem affine (s : Finset ι) (a l : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hl : ∀ i ∈ s, 0 < l i) (hn : (∑ i ∈ s, a i/l i) = 1) {k : ℕ} (hk : 1 ≤ k)
    {x : ℕ → ℝ} (hz : x 0 = 0) (hx : ∀ j ≥ 5*k, x j = 0) (u v : ℝ) :
    HasSum (fun j => coeff s a l k x j * (u + v * (j:ℝ)))
      (u + v * ∑ i ∈ s, a i / l i / l i) := by
  have hm := total_mass s a l hl
  rw [hn] at hm
  have ht := (bank_bound s a l ha hl (α:=1/4) (by norm_num) le_rfl hk).1
  have hi := finite_prefix hx
  refine Moments.affine (Q := fun j => x j + bank s a l k j)
    hm (total_first s a l hl) ?_ (hi.1.add ht) ?_ u v
  · simp only [hz,bank_zero s a l ha hk (Nat.zero_le _),zero_add]
  · exact (hi.2.add (bank_first s a l ha hl k)).congr (fun j => by simp [Moments.first,mul_add])

/-- A single annihilator at the stride B for all j>B. Its roots may repeat. -/
theorem recurrence (s : Finset ι) (a l : ι → ℝ) {k B : ℕ} (hk : 1 ≤ k)
    (hB : 8*k ≤ B) {x : ℕ → ℝ} (hx : ∀ j ≥ 5*k, x j = 0) :
    ∃ P : Polynomial ℝ, P.Monic ∧ P.natDegree = s.card ∧
      ∀ j > B, ∑ m ∈ Finset.range (P.natDegree+1),
        P.coeff m * coeff s a l k x (j+B*m) = 0 := by
  let F := fun i => Polynomial.X - Polynomial.C (Real.exp (-(l i))^B)
  let P := ∏ i ∈ s, F i
  have hm : ∀ i ∈ s, (F i).Monic := fun _ _ => Polynomial.monic_X_sub_C _
  refine ⟨P,Polynomial.monic_prod_of_monic s F hm,?_,?_⟩
  · unfold P
    rw [Polynomial.natDegree_prod_of_monic s F hm]
    simp only [F,Polynomial.natDegree_X_sub_C]
    simp
  intro j hj
  have hcut : 5*k+3 ≤ j := by omega
  simp_rw [coeff_tail s a l hk hx hcut,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have root : P.eval (Real.exp (-(l i))^B) = 0 := by
    unfold P
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hi (by simp [F])
  calc
    _ = mode (a i) (l i) k j * P.eval (Real.exp (-(l i))^B) := by
      rw [Polynomial.eval_eq_sum_range,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [pow_mul]
      ring
    _ = 0 := by rw [root,mul_zero]

/-- Simultaneous membership in the article's filter class at stride B. -/
theorem admissible (s : Finset ι) (a l : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hl : ∀ i ∈ s, 0 < l i) (hn : (∑ i ∈ s, a i/l i) = 1)
    {k B : ℕ} (hk : 1 ≤ k) (hB : 8*k ≤ B)
    {x : ℕ → ℝ} (hz : x 0 = 0) (hx : ∀ j ≥ 5*k, x j = 0) :
    (∀ u v : ℝ, HasSum (fun j => coeff s a l k x j * (u + v * (j:ℝ)))
      (u + v * ∑ i ∈ s, a i / l i / l i)) ∧
    Summable (fun j : ℕ => (1+(j:ℝ)^2)*|coeff s a l k x j|) ∧
    ∃ P : Polynomial ℝ, P.Monic ∧ P.natDegree = s.card ∧
      ∀ j > B, ∑ m ∈ Finset.range (P.natDegree+1),
        P.coeff m * coeff s a l k x (j+B*m) = 0 :=
  ⟨affine s a l ha hl hn hk hz hx,weighted_coeff s a l hl hk hx,
    recurrence s a l hk hB hx⟩
#print axioms recent_zero
#print axioms coeff_post
#print axioms mode_exp
#print axioms coeff_tail
#print axioms weighted_step
#print axioms weighted_coeff
#print axioms finite_prefix
#print axioms affine
#print axioms recurrence
#print axioms admissible
end
end Periodic.Realization
