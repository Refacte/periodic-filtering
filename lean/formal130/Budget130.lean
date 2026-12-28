import Innovation129
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Filter129.Innovation Finset
namespace Filter130.Budget
noncomputable section

def price (r x : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, debit x r i

def decay (r : ℕ → ℝ) : ℕ → ℝ
 | 0 => 1
 | n+1 => r n * decay r n

variable (r : ℕ → ℝ) (h : ∀ i, 0 < r i) (g : ∀ i, r i < 1)
include h g

theorem bounds (n : ℕ) : 0 < decay r n ∧ decay r n ≤ 1 := by
  induction n with
  | zero => simp [decay]
  | succ n ih =>
    rw [decay]
    exact ⟨mul_pos (h n) ih.1, by nlinarith [h n, g n]⟩

theorem denom (n : ℕ) : 0 < 1 - decay r (n+1)^2 := by
  have hb := bounds r h g n
  rw [decay]
  have ho : 0 < r n * decay r n := mul_pos (h n) hb.1
  have hi : r n * decay r n < 1 := by nlinarith [g n, h n]
  nlinarith

theorem nonneg (x : ℕ → ℝ) (n : ℕ) : 0 ≤ price r x n := by
  apply sum_nonneg
  intro i _
  exact div_nonneg (sq_nonneg _) (by nlinarith [g i, h i])

omit h g in
theorem scalar (a b p t C : ℝ) (hC : 0 ≤ C) (ha : a^2 ≤ (1-p^2)*C)
    (hp : 0 < p) (hp' : p ≤ 1) (ht : 0 < t) (ht' : t < 1) :
    (t*a+b)^2 ≤ (1-(t*p)^2)*(C+b^2/(1-t^2)) := by
  have d : 0 < 1-t^2 := by nlinarith
  by_cases he : p = 1
  · subst p
    have h0 : a = 0 := by nlinarith
    rw [h0, mul_zero, zero_add, mul_one, mul_add, mul_div_cancel₀ _ d.ne']
    nlinarith
  · have dp : 0 < 1-p^2 := by nlinarith [lt_of_le_of_ne hp' he]
    have h1 : a^2/(1-p^2) ≤ C := (div_le_iff₀ dp).mpr (by linarith)
    have h2 : 0 ≤ 1-(t*p)^2 := by
      have : 0 < t*p := mul_pos ht hp
      have : t*p ≤ 1 := by nlinarith
      nlinarith [mul_pos ht hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left h1 (b^2/(1-t^2))) h2)
    field_simp
    nlinarith [sq_nonneg ((1-t^2)*a-t*(1-p^2)*b)]

theorem lower (x : ℕ → ℝ) (n : ℕ) :
    negpart (x n-decay r n*x 0)^2 ≤ (1-decay r n^2)*price r x n := by
  induction n with
  | zero => simp [decay,price,negpart]
  | succ n ih =>
    set a := negpart (x n - decay r n * x 0)
    set b := negpart (x (n+1)-r n*x n)
    have ha : 0 ≤ a := le_max_left _ _
    have hb : 0 ≤ b := le_max_left _ _
    have aux : negpart (x (n+1)-r n*decay r n*x 0) ≤ r n*a+b := by
      apply max_le (add_nonneg (mul_nonneg (h n).le ha) hb)
      have h1 : -(x n-decay r n*x 0) ≤ a := le_max_right _ _
      have h2 : -(x (n+1)-r n*x n) ≤ b := le_max_right _ _
      linarith [mul_le_mul_of_nonneg_left h1 (h n).le]
    rw [decay,price,sum_range_succ]
    apply (pow_le_pow_left₀ (show 0 ≤ negpart _ from le_max_left _ _) aux 2).trans
    exact scalar a b _ _ _ (nonneg r h g x n) ih (bounds r h g n).1 (bounds r h g n).2 (h n) (g n)

theorem realization (a : ℝ) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∃ x : ℕ → ℝ, x 0 = a ∧ x n = decay r n * a - (1-decay r n^2)*t ∧
        price r x n = (1-decay r n^2)*t^2 := by
  induction n generalizing t with
  | zero => exact ⟨fun _ => a, rfl, by simp [decay], by simp [decay, price]⟩
  | succ n ih =>
    obtain ⟨y,h0,hy,hc⟩ := ih (r n*t) (mul_nonneg (h n).le ht)
    let x := fun i => if i ≤ n then y i else r n * decay r n * a - (1-(r n * decay r n)^2)*t
    have hx : ∀ i ≤ n, x i = y i := fun i hi => if_pos hi
    have hf : x (n+1) = r n*decay r n*a - (1-(r n * decay r n)^2)*t := if_neg (by omega)
    refine ⟨x, (hx 0 (Nat.zero_le n)).trans h0, by rw [decay,hf],?_⟩
    have hp : price r x n = price r y n := by
      apply sum_congr rfl
      intro i hi
      have hv := mem_range.mp hi
      unfold debit
      rw [hx i (by omega), hx (i+1) (by omega)]
    have hd : 0 < 1-r n^2 := by nlinarith [h n,g n]
    have he : x (n+1)-r n*x n = -((1-r n^2)*t) := by rw [hf,hx n le_rfl,hy]; ring
    have hh : debit x r n = (1-r n^2)*t^2 := by
      unfold debit negpart
      rw [he,neg_neg,max_eq_right (mul_nonneg hd.le ht),div_eq_iff hd.ne']
      ring
    rw [show price r x (n+1) = price r x n + debit x r n by unfold price; rw [sum_range_succ],
        hp,hc,hh,decay]
    ring

theorem first_failure (a A B : ℝ) (ha : 0 ≤ a) (hA : 0 ≤ A) (n : ℕ) :
    (∃ x : ℕ → ℝ, x 0 = a ∧ x (n+1) ≤ -A ∧ price r x (n+1) ≤ B) ↔
      (A+decay r (n+1)*a)^2 / (1-decay r (n+1)^2) ≤ B := by
  have hd := denom r h g n
  have hp := (bounds r h g (n+1)).1
  have hw := add_nonneg hA (mul_nonneg hp.le ha)
  constructor
  · rintro ⟨x,h0,hx,hb⟩
    have h1 := lower r h g x (n+1)
    rw [h0] at h1
    have hu : A+decay r (n+1)*a ≤ negpart (x (n+1)-decay r (n+1)*a) :=
      le_trans (by linarith : A+decay r (n+1)*a ≤ -(x (n+1)-decay r (n+1)*a)) (le_max_right _ _)
    rw [div_le_iff₀ hd,mul_comm B]
    exact (pow_le_pow_left₀ hw hu 2).trans (h1.trans (mul_le_mul_of_nonneg_left hb hd.le))
  · intro hh
    obtain ⟨x,h0,hx,hc⟩ := realization r h g a (n+1) _ (div_nonneg hw hd.le)
    refine ⟨x,h0,?_,?_⟩
    · rw [hx,mul_div_cancel₀ _ hd.ne']
      linarith
    · rw [hc]
      apply le_trans _ hh
      apply le_of_eq
      field_simp

#print axioms bounds
#print axioms denom
#print axioms nonneg
#print axioms scalar
#print axioms lower
#print axioms realization
#print axioms first_failure
end
end Filter130.Budget
