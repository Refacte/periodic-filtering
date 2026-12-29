import Boxes133
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset Filter133.Boxes
namespace Filter134.Translation
noncomputable section

def alpha (r : ℝ) := (1-r)/(1+r)
def slope (r t : ℝ) := t*r^2/den r t

theorem slope_square (r t : ℝ) :
    (1-r)*den r t - (1+r)*(t*den r t - t*r^2) =
    (1-r)*(1-(1+r)*t)^2 := by
  unfold den
  ring

theorem alpha_pos {r : ℝ} (hr : 0 < r) (hu : r < 1) : 0 < alpha r :=
  div_pos (by linarith) (by linarith)

theorem slope_bounds {r t : ℝ} (hr : 0 < r) (hu : r < 1) (ht : 0 ≤ t) (hw : t ≤ 1) :
    0 ≤ slope r t ∧ slope r t ≤ t ∧ t-slope r t ≤ alpha r := by
  have ⟨hd,hl,_⟩ := bounds hr hu ht hw
  have hm : 0 < 1+r := by linarith
  unfold slope alpha
  refine ⟨by positivity,(div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hl ht),?_⟩
  rw [sub_div' hd.ne',div_le_div_iff₀ hd hm]
  linarith only [slope_square r t,
    mul_nonneg (show 0 ≤ 1-r by linarith) (sq_nonneg (1-(1+r)*t))]

theorem linear_charge {r t x y E : ℝ} (hr : 0 < r) (hu : r < 1) (ht : 0 ≤ t)
    (hw : t ≤ 1) (hE : 0 ≤ E) (hb : x ≤ E ∨ y ≤ E) :
    price r t x y ≤ max 0 (y-x) + alpha r * E := by
  obtain ⟨hp,hq,hl⟩ := slope_bounds hr hu ht hw
  have h : 0 ≤ t - slope r t := sub_nonneg.mpr hq
  have h₁ := mul_le_mul_of_nonneg_right hl hE
  have h₂ : y-x ≤ max 0 (y-x) := le_max_right _ _
  have h₃ : 0 ≤ max 0 (y-x) := le_max_left _ _
  change t*y - slope r t*x ≤ _
  rcases hb with hx|hy
  · have h₄ := mul_le_mul_of_nonneg_left hx h
    have h₅ := mul_le_mul_of_nonneg_left h₂ ht
    have h₆ := mul_le_mul_of_nonneg_right hw h₃
    linarith
  · have h₄ := mul_le_mul_of_nonneg_left hy h
    have h₅ := mul_le_mul_of_nonneg_left h₂ hp
    have h₆ := mul_le_mul_of_nonneg_right (hq.trans hw) h₃
    linarith

theorem pair_charge {r a b A B E : ℝ} (hr : 0 < r) (hu : r < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h : A^2-a^2 ≤ E ∨ B^2-b^2 ≤ E) :
    val r A B - val r a b ≤ max 0 ((B^2-b^2)-(A^2-a^2)) + alpha r*E := by
  obtain ⟨t,ht,hw,hv⟩ := attained (b:=B) hr hu hA
  have he := dual_le hr hu ha hb ht hw
  have hx := linear_charge hr hu ht hw hE h
  have hsub : price r t (A^2-a^2) (B^2-b^2) =
      price r t (A^2) (B^2) - price r t (a^2) (b^2) := by unfold price; ring
  linarith

def perturb (x y : ℕ → ℝ) (i : ℕ) := (y i)^2-(x i)^2
def variation (e : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, max 0 (e (i+1)-e i)
def mass (r : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, alpha (r i)

theorem path_charge (r x y : ℕ → ℝ) (n : ℕ) (E : ℝ)
    (hr : ∀ i < n, 0 < r i) (hu : ∀ i < n, r i < 1)
    (hx : ∀ i ≤ n, 0 ≤ x i) (hy : ∀ i ≤ n, 0 ≤ y i) (hE : 0 ≤ E)
    (he : ∀ i < n, perturb x y i ≤ E ∨ perturb x y (i+1) ≤ E) :
    path r y n - path r x n ≤ variation (perturb x y) n + mass r n * E := by
  unfold path variation mass
  rw [← sum_sub_distrib,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  exact pair_charge (hr i hi') (hu i hi') (hx i hi'.le)
    (hx (i+1) hi') (hy i hi'.le) hE (he i hi')

theorem diagonal {r a : ℝ} (hr : 0 < r) (hu : r < 1) (ha : 0 ≤ a) :
    val r a a = alpha r * a^2 := by
  have h : r*a ≤ a := mul_le_of_le_one_left ha hu.le
  unfold Filter133.Boxes.val alpha
  split
  · rename_i hs
    have h0 : a = 0 := by nlinarith
    rw [h0]
    ring
  · rw [if_neg (not_lt.mpr h)]
    have hd : 0 < 1-r^2 := by nlinarith
    have hp : 0 < 1+r := by linarith
    field_simp
    ring

theorem exact_shift (r : ℕ → ℝ) (n : ℕ) (a b : ℝ)
    (hr : ∀ i < n, 0 < r i) (hu : ∀ i < n, r i < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    path r (fun _ => b) n - path r (fun _ => a) n = mass r n * (b^2-a^2) := by
  unfold path mass
  rw [← sum_sub_distrib,sum_mul]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [diagonal (hr i hi') (hu i hi') hb,diagonal (hr i hi') (hu i hi') ha]
  ring

theorem ratio_price {k : ℝ} (hk : 272 ≤ k) :
    alpha ((k-21)/(k+3)) = 12/(k-9) := by
  have hk₁ : 0 < k+3 := by linarith
  have hk₂ : 0 < k-9 := by linarith
  have hk₃ : 0 < 1+(k-21)/(k+3) := by
    have h : 0 < k-21 := by linarith
    positivity
  unfold alpha
  rw [div_eq_div_iff hk₃.ne' hk₂.ne']
  field_simp
  ring

theorem doubling_pair {k a : ℝ} (hk : 272 ≤ k) (ha : a ≤ 1) :
    12 / (2*k-a-9) + 12 / (2*k-a-7) < 12 / (k-9) := by
  have hp : 0 < k-9 := by linarith
  have hq : 0 < 2*k-a-9 := by linarith
  have hr : 0 < 2*k-a-7 := by linarith
  have h₁ : 12 / (2*k-a-9) < 6 / (k-9) := (div_lt_div_iff₀ hq hp).mpr (by linarith)
  have h₂ : 12 / (2*k-a-7) < 6 / (k-9) := (div_lt_div_iff₀ hr hp).mpr (by linarith)
  rw [show (12:ℝ) / (k-9) = 6/(k-9)+6/(k-9) by ring]
  exact add_lt_add h₁ h₂

#print axioms slope_square
#print axioms alpha_pos
#print axioms slope_bounds
#print axioms linear_charge
#print axioms pair_charge
#print axioms path_charge
#print axioms diagonal
#print axioms exact_shift
#print axioms ratio_price
#print axioms doubling_pair
end
end Filter134.Translation
