import Translation134
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter133.Boxes Filter134.Translation intervalIntegral
open MeasureTheory (volume)
namespace Filter135.Excess
noncomputable section
set_option maxHeartbeats 1300000

def speed (a x : ℝ) := Real.sqrt (x^2-a^2)
def H (a x : ℝ) := (x^2-a^2)/2 + ∫ z in a..x, speed a z

theorem continuous_speed (a : ℝ) : Continuous (speed a) := by
  exact ((continuous_id.pow 2).sub continuous_const).sqrt

theorem tangent {a m z : ℝ} (ha : 0 ≤ a) (hm : a < m) (hz : a ≤ z) :
    speed a z ≤ (m*z-a^2)/speed a m := by
  have hp : 0 < m^2-a^2 := by nlinarith
  have hq : 0 ≤ z^2-a^2 := by nlinarith
  have h : 0 < speed a m := Real.sqrt_pos.mpr hp
  have hn : 0 ≤ m*z-a^2 := by nlinarith
  have hs : (speed a z * speed a m)^2 ≤ (m*z-a^2)^2 := by
    unfold speed
    rw [mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hq]
    nlinarith only [sq_nonneg (a*(m-z))]
  apply (le_div_iff₀ h).mpr
  nlinarith only [hs,hn]

theorem midpoint {a x y : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hy : x < y) :
    (∫ z in x..y, speed a z) ≤ (y-x)*speed a ((x+y)/2) := by
  let m := (x+y)/2
  have hm : a < m := by unfold m; linarith
  have hp : 0 < m^2-a^2 := by nlinarith
  have ht : 0 < speed a m := Real.sqrt_pos.mpr hp
  have hc : Continuous (fun z : ℝ => m*z) := continuous_const.mul continuous_id
  have hg : Continuous (fun z : ℝ => (m*z-a^2)/speed a m) :=
    (hc.sub continuous_const).div_const _
  have hh := integral_mono_on (μ:=volume) hy.le
    ((continuous_speed a).intervalIntegrable x y) (hg.intervalIntegrable x y)
    (fun _ h => tangent ha hm (hx.trans h.1))
  refine hh.trans_eq ?_
  change _ = (y-x)*speed a m
  rw [integral_div,integral_sub (hc.intervalIntegrable x y)
    (continuous_const.intervalIntegrable x y),integral_const_mul,
    integral_id,integral_const,smul_eq_mul,div_eq_iff ht.ne',
    mul_assoc,← sq,show speed a m ^ 2 = m^2-a^2 by exact Real.sq_sqrt hp.le]
  unfold m
  ring

theorem subtract (a x y : ℝ) :
    H a y - H a x = (y^2-x^2)/2 + ∫ z in x..y, speed a z := by
  have h := integral_add_adjacent_intervals (μ:=volume)
    ((continuous_speed a).intervalIntegrable a x)
    ((continuous_speed a).intervalIntegrable x y)
  unfold H
  linarith only [h]

theorem ordered {a x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    H a x ≤ H a y := by
  have hv : (0:ℝ) ≤ ∫ z in x..y, speed a z :=
    integral_nonneg hy (fun _ _ => Real.sqrt_nonneg _)
  nlinarith [subtract a x y]

theorem down {r a x y : ℝ} (hr : 0 < r) (hu : r < 1)
    (ha : 0 ≤ a) (hy : a ≤ y) (hx : y ≤ x) :
    H a y - H a x ≤ val r x y - a^2*alpha r := by
  have ht : 0 < 1+r := by linarith
  have hv := dual_le hr hu (by linarith : 0 ≤ x) (by linarith : 0 ≤ y)
    (by positivity : 0 ≤ 1/(1+r)) ((div_le_iff₀ ht).mpr (by linarith))
  have eq : price r (1/(1+r)) (x^2) (y^2) =
      (y^2-x^2)/2 + alpha r*((x^2+y^2)/2) := by
    unfold price den alpha
    rw [show 1 - (1-r^2)*(1/(1+r)) = r by field_simp; ring]
    field_simp
    ring
  have ih : (0:ℝ) ≤ ∫ z in y..x, speed a z :=
    integral_nonneg hx (fun _ _ => Real.sqrt_nonneg _)
  have he := mul_le_mul_of_nonneg_left (show a^2 ≤ (x^2+y^2)/2 by nlinarith)
    (alpha_pos hr hu).le
  linarith only [hv,eq,ih,he,subtract a y x]

theorem up {r a x y : ℝ} (hr : 0 < r) (hu : r < 1)
    (ha : 0 ≤ a) (hx : a ≤ x) (hy : x < y) :
    H a y - H a x ≤ val r x y - a^2*alpha r := by
  have ht : 0 < 1+r := by linarith
  have hv : 0 < 1-r^2 := by nlinarith
  let m := (x+y)/2
  let b := speed a m
  have hm : a < m := by unfold m;linarith
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hs : b^2 = m^2-a^2 := Real.sq_sqrt (by nlinarith)
  have hi := midpoint ha hx hy
  change _ ≤ (y-x)*b at hi
  rw [subtract]
  refine (add_le_add le_rfl hi).trans ?_
  unfold val
  rw [if_neg (by nlinarith : ¬ y ≤ r*x)]
  split
  · rename_i h
    have h₁ : 0 ≤ m-b := by nlinarith
    have h₂ : y-x ≥ alpha r*(m+b) := by
      have h₃ := mul_le_mul_of_nonneg_left (show m+b ≤ x+y by unfold m at *; linarith)
        (alpha_pos hr hu).le
      apply h₃.trans
      unfold alpha
      rw [div_mul_eq_mul_div, div_le_iff₀ ht]
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ h₁
    have h₄ := congrArg (fun z : ℝ => alpha r*z) hs
    dsimp at h₄
    unfold m at h₃ h₄
    linarith only [h₃,h₄]
  · have he :
        ((y-r*x)^2/(1-r^2)-a^2*alpha r-((y^2-x^2)/2+(y-x)*b))* (4*alpha r) =
        ((y-x)-2*alpha r*b)^2 := by
      rw [show a^2 = ((x+y)/2)^2-b^2 by unfold m at hs;linarith]
      unfold alpha
      field_simp
      ring
    have hh : 0 < 4*alpha r := by have := alpha_pos hr hu; positivity
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ hh
    rw [he]
    exact sq_nonneg _

theorem edge {r a x y : ℝ} (hr : 0 < r) (hu : r < 1)
    (ha : 0 ≤ a) (hx : a ≤ x) (hy : a ≤ y) :
    H a y - H a x ≤ val r x y - a^2*alpha r := by
  rcases le_or_gt y x with h|h
  · exact down hr hu ha hy h
  · exact up hr hu ha hx h

theorem initial {r a x y : ℝ} (hr : 0 < r) (hu : r < 1)
    (ha : 0 < a) (hx : 0 ≤ x) (hl : x < a) (hy : a ≤ y) :
    H a y < val r x y - a^2*alpha r := by
  have h := edge hr hu ha.le (x:=a) le_rfl hy
  have hh : H a a = 0 := by simp [H]
  have hlower := ordered (a:=a) ha.le hy
  have hv : 0 < val r a y := by
    linarith only [mul_pos (sq_pos_of_pos ha) (alpha_pos hr hu), h, hlower]
  obtain ⟨t,ht,hw,he⟩ := attained (b:=y) hr hu ha.le
  have ht' : 0 < t := by
    rcases ht.eq_or_lt with heq|hlt
    · rw [← heq] at he
      simp [price] at he
      linarith
    · exact hlt
  have hp : 0 < t*r^2/den r t := div_pos (by positivity) (bounds hr hu ht hw).1
  have he' := dual_le hr hu hx (ha.le.trans hy) ht hw
  have hd := mul_lt_mul_of_pos_left (show x^2 < a^2 by nlinarith) hp
  unfold price at he he'
  linarith only [hd,he,he',h,hh]

def draw (r x : ℕ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max 0 (draw r x a n + val (r n) (x n) (x (n+1))-a^2*alpha (r n))

theorem draw_nonneg (r x : ℕ → ℝ) (a : ℝ) (n : ℕ) : 0 ≤ draw r x a n := by
  cases n <;> simp [draw]

theorem before {r x : ℕ → ℝ} {a : ℝ} (hr : ∀ n, 0 < r n) (hu : ∀ n, r n < 1)
    (ha : 0 < a) (hx : ∀ n, 0 ≤ x n) (h₀ : x 0 = 0) (n : ℕ) :
    a ≤ x n → H a (x n) < draw r x a n := by
  induction n with
  | zero => intro h; linarith
  | succ n ih =>
    intro h
    rw [draw]
    apply lt_of_lt_of_le _ (le_max_right _ _)
    by_cases h₁ : a ≤ x n
    · linarith only [ih h₁, edge (hr n) (hu n) ha.le h₁ h]
    · linarith only [draw_nonneg r x a n, initial (hr n) (hu n) ha (hx n) (lt_of_not_ge h₁) h]

theorem test {r x : ℕ → ℝ} {a : ℝ} (hr : ∀ n, 0 < r n) (hu : ∀ n, r n < 1)
    (ha : 0 < a) (hb : a ≤ 1) (hx : ∀ n, 0 ≤ x n) (h₀ : x 0 = 0)
    (n : ℕ) (budget : draw r x a n ≤ H a 1) : x n < 1 := by
  by_contra! h
  exact (not_lt.mpr ((budget.trans (ordered zero_le_one h)))) (before hr hu ha hx h₀ n (hb.trans h))

def charge (r x : ℕ → ℝ) (a : ℝ) (i : ℕ) : ℝ :=
  val (r i) (x i) (x (i+1)) - a^2*alpha (r i)

def total (f : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, f i

theorem suffix_witness {r x f : ℕ → ℝ} {a : ℝ}
    (h : ∀ i, charge r x a i ≤ f i) (n : ℕ) :
    ∃ l ≤ n, draw r x a n ≤ total f n - total f l := by
  induction n with
  | zero => exact ⟨0,le_rfl,by simp [draw]⟩
  | succ n ih =>
    rw [draw]
    rcases le_total (draw r x a n + val (r n) (x n) (x (n+1))-a^2*alpha (r n)) 0 with hl|hl
    · exact ⟨n+1, le_rfl, by rw [max_eq_left hl, sub_self]⟩
    · obtain ⟨l,hl₁,hl₂⟩ := ih
      refine ⟨l, Nat.le.step hl₁, ?_⟩
      have hc := h n
      unfold charge at hc
      have ht : total f (n+1) = total f n + f n := Finset.sum_range_succ _ _
      rw [max_eq_right hl]
      linarith only [ht,hl₂,hc]

theorem interval_test {r x f : ℕ → ℝ} {a : ℝ} (hr : ∀ n, 0 < r n) (hu : ∀ n, r n < 1)
    (ha : 0 < a) (hb : a ≤ 1) (hx : ∀ n, 0 ≤ x n) (h₀ : x 0 = 0)
    (h : ∀ i, charge r x a i ≤ f i)
    (n : ℕ) (budget : ∀ l ≤ n, total f n - total f l ≤ H a 1) : x n < 1 := by
  obtain ⟨l,hl,hv⟩ := suffix_witness h n
  exact test hr hu ha hb hx h₀ n (hv.trans (budget l hl))

def signed (r b x : ℕ → ℝ) (a E : ℝ) (i : ℕ) : ℝ :=
  val (r i) (b i) (b (i+1)) + max 0 (perturb b x (i+1)-perturb b x i) -
    (a^2-E)*alpha (r i)

theorem signed_test {r x b : ℕ → ℝ} {a E : ℝ} (hr : ∀ n, 0 < r n) (hu : ∀ n, r n < 1)
    (ha : 0 < a) (hb : a ≤ 1) (hx : ∀ n, 0 ≤ x n) (h₀ : x 0 = 0)
    (h : ∀ i, 0 ≤ b i) (hE : 0 ≤ E)
    (he : ∀ i, perturb b x i ≤ E ∨ perturb b x (i+1) ≤ E)
    (n : ℕ) (budget : ∀ l ≤ n,
      total (signed r b x a E) n - total (signed r b x a E) l ≤ H a 1) : x n < 1 := by
  refine interval_test hr hu ha hb hx h₀ ?_ n budget
  intro i
  unfold charge signed perturb
  linarith only [pair_charge (hr i) (hu i) (h i) (h (i+1)) (hx i) hE (he i)]

#print axioms continuous_speed
#print axioms tangent
#print axioms midpoint
#print axioms subtract
#print axioms ordered
#print axioms down
#print axioms up
#print axioms edge
#print axioms initial
#print axioms draw_nonneg
#print axioms before
#print axioms test
#print axioms suffix_witness
#print axioms interval_test
#print axioms signed_test
end
end Filter135.Excess
