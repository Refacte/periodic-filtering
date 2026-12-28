import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
Real interpretation of signed interval tests for the centered debit of Section 855.
The current sample is x = X(k+1) and the previous sample is y = X(k-1).
The same positive reserve c applies at both sites. All subtractions in the
certificate are signed. The input enclosures remain hypotheses.
-/

namespace Filter131.Intervals

noncomputable def centered (k x c : ℝ) := 226*227*x/((k-1)*(k-2)*c)-1
noncomputable def ratio (k : ℝ) := (k-21)/(k+3)
noncomputable def gap (k x y c : ℝ) :=
  centered k x c - ratio k * centered (k-2) y c
noncomputable def debit (k x y c : ℝ) :=
  (max 0 (-gap k x y c))^2 / (1-(ratio k)^2)

def margin {R : Type} [Ring R] (k lo hi C : R) :=
  (k+3)*(226*227*lo*(k-3)*(k-4)) - (k-21)*(226*227*hi*(k-1)*(k-2))
    - 24*C*(k-1)*(k-2)*(k-3)*(k-4)

def weight {R : Type} [Ring R] (k : R) := (k+3)*(k-1)*(k-2)*(k-3)*(k-4)

theorem weight_pos {k : ℝ} (hk : 252 ≤ k) : 0 < weight k := by
  have h1 : 0 < k-1 := by linarith
  have h2 : 0 < k-2 := by linarith
  have h3 : 0 < k-3 := by linarith
  have h4 : 0 < k-4 := by linarith
  unfold weight
  positivity

theorem variance_pos {k : ℝ} (hk : 252 ≤ k) : 0 < 1-(ratio k)^2 := by
  have hh : 0 < k+3 := by linarith
  have h0 : 0 < ratio k := div_pos (by linarith) hh
  have h1 : ratio k < 1 := (div_lt_one hh).mpr (by linarith)
  nlinarith

theorem clear_gap {k c : ℝ} (hk : 252 ≤ k) (hc : 0 < c) (x y S : ℝ) :
    gap k x y c * (weight k * (S*c)) = margin k (S*x) (S*y) (S*c) := by
  have h1 : 0 < k-1 := by linarith
  have h2 : 0 < k-2 := by linarith
  have h3 : 0 < k-3 := by linarith
  have h4 : 0 < k-4 := by linarith
  have h5 : 0 < k+3 := by linarith
  unfold gap centered ratio weight margin
  rw [show k-2-1 = k-3 by ring, show k-2-2 = k-4 by ring]
  field_simp
  ring

theorem margin_le {k x y c lo hi C S : ℝ} (hk : 252 ≤ k) (hc : 0 < c)
    (hlo : lo ≤ S*x) (hhi : S*y ≤ hi) (hC : S*c ≤ C) :
    margin k lo hi C ≤ gap k x y c * (weight k * (S*c)) := by
  have h1 : 0 < k-1 := by linarith
  have h2 : 0 < k-2 := by linarith
  have h3 : 0 < k-3 := by linarith
  have h4 : 0 < k-4 := by linarith
  have h5 : 0 < k-21 := by linarith
  rw [clear_gap hk hc]
  unfold margin
  exact sub_le_sub (sub_le_sub
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlo (by positivity))
        h3.le) h4.le) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi (by positivity))
        h1.le) h2.le) h5.le))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hC (by positivity)) h1.le) h2.le) h3.le) h4.le)

theorem free_scaled {k x y c lo hi C S : ℝ} (hk : 252 ≤ k) (hc : 0 < c) (hS : 0 < S)
    (hlo : lo ≤ S*x) (hhi : S*y ≤ hi) (hC : S*c ≤ C) (hm : 0 < margin k lo hi C) :
    0 < gap k x y c ∧ debit k x y c = 0 := by
  have hp := hm.trans_le (margin_le hk hc hlo hhi hC)
  have hd := mul_pos (weight_pos hk) (mul_pos hS hc)
  have hg : 0 < gap k x y c := pos_of_mul_pos_left hp hd.le
  refine ⟨hg, ?_⟩
  simp [debit, max_eq_left (neg_nonpos.mpr hg.le)]

theorem free {k x y c lo hi : ℝ} (hk : 252 ≤ k) (hc : 0 < c)
    (hlo : lo ≤ x) (hhi : y ≤ hi)
    (hm : 24*c*(k-1)*(k-2)*(k-3)*(k-4) <
      (k+3)*(226*227*lo*(k-3)*(k-4)) - (k-21)*(226*227*hi*(k-1)*(k-2))) :
    0 < gap k x y c ∧ debit k x y c = 0 := by
  exact free_scaled hk hc (S := 1) (C := c) (lo := lo) (hi := hi) one_pos
    (by simpa using hlo) (by simpa using hhi) (by simp) (sub_pos.mpr hm)

theorem free_int {k lo hi C S : ℤ} {x y c : ℝ} (hk : 252 ≤ k) (hc : 0 < c) (hS : 0 < S)
    (hlo : (lo : ℝ) ≤ S*x) (hhi : (S : ℝ)*y ≤ hi) (hC : (S : ℝ)*c ≤ C)
    (hm : 0 < margin k lo hi C) :
    0 < gap k x y c ∧ debit k x y c = 0 := by
  apply free_scaled (by exact_mod_cast hk) hc (by exact_mod_cast hS) hlo hhi hC
  unfold margin at hm ⊢
  exact_mod_cast hm

/-- A lower endpoint for the scaled reserve is needed only if one allows a deficit. -/
theorem debit_cap {k x y c lo hi C D S ε : ℝ} (hk : 252 ≤ k) (hc : 0 < c) (hS : 0 < S)
    (hlo : lo ≤ S*x) (hhi : S*y ≤ hi) (hC : S*c ≤ C) (hD : D ≤ S*c) (he : 0 ≤ ε)
    (hm : -ε * (weight k * D) ≤ margin k lo hi C) :
    -ε ≤ gap k x y c ∧ debit k x y c ≤ ε^2 / (1-(ratio k)^2) := by
  have hw := weight_pos hk
  have hd := mul_pos hw (mul_pos hS hc)
  have hg : -ε ≤ gap k x y c := by
    apply (mul_le_mul_iff_left₀ hd).mp
    exact (mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left hD hw.le)
      (neg_nonpos.mpr he)).trans (hm.trans (margin_le hk hc hlo hhi hC))
  refine ⟨hg, div_le_div_of_nonneg_right ?_ (variance_pos hk).le⟩
  exact pow_le_pow_left₀ (le_max_left _ _) (max_le he (by linarith only [hg])) 2

/-- Exact squared cost comparison with all divisions removed. -/
theorem cost_iff {k A T U B : ℝ} (hk : 252 ≤ k) (hT : 0 < T) (hB : 0 < B) :
    (A/T)^2 / (1-(ratio k)^2) ≤ U/B ↔
    B*(A*(k+3))^2 ≤ U*T^2*(48*(k-9)) := by
  rw [div_le_div_iff₀ (variance_pos hk) hB]
  have h : 0 < k+3 := by linarith
  unfold ratio
  field_simp
  ring_nf

/-- Use any nonnegative integer A dominating the negative margin.
The least such choice is max 0 (-margin k lo hi C). -/
theorem cost_int {k lo hi C D S A U B : ℤ} {x y c : ℝ} (hk : 252 ≤ k)
    (hc : 0 < c) (hS : 0 < S) (hlo : (lo : ℝ) ≤ S*x) (hhi : (S : ℝ)*y ≤ hi)
    (hC : (S : ℝ)*c ≤ C) (hD : (D : ℝ) ≤ S*c)
    (hD0 : 0 < D) (hA : 0 ≤ A) (hB : 0 < B) (hm : -A ≤ margin k lo hi C)
    (hu : B*(A*(k+3))^2 ≤ U*(weight k * D)^2*(48*(k-9))) :
    debit k x y c ≤ (U : ℝ)/B := by
  have hk' : (252 : ℝ) ≤ k := by exact_mod_cast hk
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have ht := mul_pos (weight_pos hk') (show (0 : ℝ) < D by exact_mod_cast hD0)
  have he := div_nonneg (show (0 : ℝ) ≤ A by exact_mod_cast hA) ht.le
  have hm' : -((A : ℝ)/(weight (k : ℝ) * D)) * (weight (k : ℝ) * D) ≤
      margin (k : ℝ) lo hi C := by
    rw [neg_mul, div_mul_cancel₀ _ ht.ne']
    unfold margin at hm ⊢
    exact_mod_cast hm
  refine (debit_cap hk' hc hS' hlo hhi hC hD he hm').2.trans ?_
  apply (cost_iff hk' ht hB').mpr
  unfold weight at hu ⊢
  exact_mod_cast hu

/-- A finite set may be either parity of a block, including its incoming edge.
Endpoints are indexed by the input sample, reserves by the current step. -/
theorem free_sum (I : Finset ℕ) (X c : ℕ → ℝ) (lo hi C : ℕ → ℤ) {S : ℤ} (hS : 0 < S)
    (hk : ∀ k ∈ I, 252 ≤ k) (hc : ∀ k ∈ I, 0 < c k)
    (hlo : ∀ k ∈ I, (lo (k+1) : ℝ) ≤ S*X (k+1))
    (hhi : ∀ k ∈ I, (S : ℝ)*X (k-1) ≤ hi (k-1))
    (hC : ∀ k ∈ I, (S : ℝ)*c k ≤ C k)
    (hm : ∀ k ∈ I, 0 < margin (k : ℤ) (lo (k+1)) (hi (k-1)) (C k)) :
    (∑ k ∈ I, debit k (X (k+1)) (X (k-1)) (c k)) = 0 := by
  apply Finset.sum_eq_zero
  intro k h
  have hk' : 252 ≤ (k : ℤ) := by exact_mod_cast hk k h
  simpa using (free_int hk' (hc k h) hS (hlo k h) (hhi k h) (hC k h) (hm k h)).2

/-- Integer allocations U k with one positive common denominator B imply
the exact per-parity budget of Section 856 when I is that parity's set. -/
theorem budget_int (I : Finset ℕ) (X c : ℕ → ℝ) (lo hi C D A U : ℕ → ℤ)
    {S B : ℤ} (hS : 0 < S) (hB : 0 < B)
    (hk : ∀ k ∈ I, 252 ≤ k) (hc : ∀ k ∈ I, 0 < c k)
    (hlo : ∀ k ∈ I, (lo (k+1) : ℝ) ≤ S*X (k+1))
    (hhi : ∀ k ∈ I, (S : ℝ)*X (k-1) ≤ hi (k-1))
    (hC : ∀ k ∈ I, (S : ℝ)*c k ≤ C k)
    (hD : ∀ k ∈ I, (D k : ℝ) ≤ S*c k)
    (hD0 : ∀ k ∈ I, 0 < D k) (hA : ∀ k ∈ I, 0 ≤ A k)
    (hm : ∀ k ∈ I, -A k ≤ margin (k : ℤ) (lo (k+1)) (hi (k-1)) (C k))
    (hu : ∀ k ∈ I, B*(A k*((k : ℤ)+3))^2 ≤
      U k*(weight (k : ℤ) * D k)^2*(48*((k : ℤ)-9)))
    (hb : 8192 * (∑ k ∈ I, U k) ≤ 4095*B) :
    (∑ k ∈ I, debit k (X (k+1)) (X (k-1)) (c k)) ≤ 4095/8192 := by
  calc
    _ ≤ ∑ k ∈ I, (U k : ℝ)/B := by
      apply Finset.sum_le_sum
      intro k h
      have hk' : 252 ≤ (k : ℤ) := by exact_mod_cast hk k h
      simpa using cost_int hk' (hc k h) hS (hlo k h) (hhi k h) (hC k h)
        (hD k h) (hD0 k h) (hA k h) hB (hm k h) (hu k h)
    _ = ((∑ k ∈ I, U k : ℤ) : ℝ)/B := by
      simp only [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    _ ≤ 4095/8192 := by
      rw [div_le_div_iff₀ (by exact_mod_cast hB) (by positivity), mul_comm _ (8192 : ℝ)]
      exact_mod_cast hb

/-- Equality at the true threshold is free. This equivalence concerns the exact
samples and reserve. An inconclusive interval test need not indicate a debit. -/
theorem zero_iff {k c : ℝ} (hk : 252 ≤ k) (hc : 0 < c) (x y : ℝ) :
    debit k x y c = 0 ↔ 0 ≤ margin k x y c := by
  have hm := clear_gap hk hc x y 1
  simp only [one_mul] at hm
  rw [← hm, mul_nonneg_iff_of_pos_right (mul_pos (weight_pos hk) hc)]
  simp [debit, div_eq_zero_iff, (variance_pos hk).ne']

/-- Literal sequence form of Section 855. Only the two reserves on this edge
have to agree. The index k-1 refers to the previous input, even at the boundary. -/
noncomputable def z (X c : ℕ → ℝ) (k : ℕ) := centered k (X (k+1)) (c k)

theorem seq_gap {k : ℕ} (X c : ℕ → ℝ) (hk : 252 ≤ k) (hp : c (k-2) = c k) :
    z X c k - ratio k * z X c (k-2) = gap k (X (k+1)) (X (k-1)) (c k) := by
  unfold z gap
  rw [hp, Nat.cast_sub (show 2 ≤ k by omega), show k-2+1 = k-1 by omega]
  norm_num

theorem seq_free_int {k : ℕ} (X c : ℕ → ℝ) {lo hi C S : ℤ} (hk : 252 ≤ k)
    (hp : c (k-2) = c k) (hc : 0 < c k) (hS : 0 < S)
    (hlo : (lo : ℝ) ≤ S*X (k+1)) (hhi : (S : ℝ)*X (k-1) ≤ hi) (hC : (S : ℝ)*c k ≤ C)
    (hm : 24*C*((k : ℤ)-1)*((k : ℤ)-2)*((k : ℤ)-3)*((k : ℤ)-4) <
      ((k : ℤ)+3)*(226*227*lo*((k : ℤ)-3)*((k : ℤ)-4)) -
      ((k : ℤ)-21)*(226*227*hi*((k : ℤ)-1)*((k : ℤ)-2))) :
    0 < z X c k - ratio k * z X c (k-2) ∧
    (max 0 (-(z X c k - ratio k * z X c (k-2))))^2 / (1-(ratio k)^2) = 0 := by
  rw [seq_gap X c hk hp]
  have hk' : 252 ≤ (k : ℤ) := by exact_mod_cast hk
  have hm' : 0 < margin (k : ℤ) lo hi C := by
    unfold margin
    exact sub_pos.mpr hm
  simpa [debit] using free_int hk' hc hS hlo hhi hC hm'

theorem seq_sum (I : Finset ℕ) (X c : ℕ → ℝ) (hk : ∀ k ∈ I, 252 ≤ k)
    (hp : ∀ k ∈ I, c (k-2) = c k) :
    (∑ k ∈ I, (max 0 (-(z X c k - ratio k * z X c (k-2))))^2 / (1-(ratio k)^2))
      = ∑ k ∈ I, debit k (X (k+1)) (X (k-1)) (c k) := by
  apply Finset.sum_congr rfl
  intro k h
  rw [seq_gap X c (hk k h) (hp k h)]
  rfl

/-- Optional strict positive lower margin P/Q, including the special case 9757/10000.
For a nonnegative target the upper reserve endpoint suffices in both places. -/
theorem gap_gt_int {k lo hi C S P Q : ℤ} {x y c : ℝ} (hk : 252 ≤ k)
    (hc : 0 < c) (hS : 0 < S) (hlo : (lo : ℝ) ≤ S*x) (hhi : (S : ℝ)*y ≤ hi)
    (hC : (S : ℝ)*c ≤ C) (hP : 0 ≤ P) (hQ : 0 < Q)
    (hm : P*(weight k * C) < Q * margin k lo hi C) :
    (P : ℝ)/Q < gap k x y c := by
  have hk' : (252 : ℝ) ≤ k := by exact_mod_cast hk
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hP' : (0 : ℝ) ≤ P := by exact_mod_cast hP
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hm' : (P : ℝ)*(weight (k : ℝ) * C) < Q * margin (k : ℝ) lo hi C := by
    unfold margin weight at hm ⊢
    exact_mod_cast hm
  have hw := weight_pos hk'
  rw [div_lt_iff₀ hQ', mul_comm _ (Q : ℝ)]
  apply (mul_lt_mul_iff_left₀ (mul_pos hw (mul_pos hS' hc))).mp
  rw [mul_assoc (Q : ℝ)]
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hw.le) hP')
    (hm'.trans_le (mul_le_mul_of_nonneg_left (margin_le hk' hc hlo hhi hC) hQ'.le))

#print axioms weight_pos
#print axioms variance_pos
#print axioms clear_gap
#print axioms margin_le
#print axioms free_scaled
#print axioms free
#print axioms free_int
#print axioms debit_cap
#print axioms cost_iff
#print axioms cost_int
#print axioms free_sum
#print axioms budget_int
#print axioms zero_iff
#print axioms seq_gap
#print axioms seq_free_int
#print axioms seq_sum
#print axioms gap_gt_int
end Filter131.Intervals
