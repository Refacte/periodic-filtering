import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Theorem 14. The same coefficient applies to the initial flux and all
later pairs of mismatch intervals. The variable cap L can be chosen as
min D (sqrt 12 - 3). Theorem 15. The infinite-series envelope and endpoints. -/
noncomputable section
namespace Filter75.Matching
open Real Finset Filter Topology
set_option maxHeartbeats 1150000

def slope (t : ℝ) := (6+t)*(1+16/(3+t)^2)/32
def left (t : ℝ) := t/(3+t)-t/4
def right (t : ℝ) := t/(3+t)+t/4
def charge (A B : ℝ) := (3+B-A)*(A^2+B^2)/2
def boundary (t : ℝ) := (7/16-9/(3+t)^2+(3+t)^2/16)/2

theorem root_props : 0 < √12-3 ∧ √12-3 ≤ 1/2 ∧ (3+(√12-3))^2 = 12 := by
  have hn := Real.sqrt_nonneg 12
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 12 by norm_num)
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem slope_root : slope (√12-3) = 7/(32*(√12-3)) := by
  unfold slope
  rw [root_props.2.2]
  have h := root_props.1
  field_simp
  nlinarith [root_props.2.2]

/-- Algebraic proof of the chord comparison without differentiating. -/
private theorem ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a ≤ b)
    (hb' : b^2 ≤ 12) :
    (b+3)*(1+16/b^2) ≤ (a+3)*(1+16/a^2) := by
  have h₁ : a*b ≤ 12 := by nlinarith
  have h₂ : 0 ≤ 16*(a*b)+48*(a+b)-(a*b)^2 := by
    have ht := mul_nonneg (show 0 ≤ 16-a*b by linarith) (mul_pos ha hb).le
    linarith
  have hh := mul_nonneg (sub_nonneg.mpr he) h₂
  field_simp
  linarith

theorem slope_anti {t L : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) (hL : L ≤ √12-3) :
    slope L ≤ slope t := by
  have hs : (3+L)^2 ≤ 12 := by nlinarith [root_props.2.2]
  have h := ratio (a:=3+t) (b:=3+L) (by linarith) (by linarith) (by linarith) hs
  unfold slope
  linarith

theorem minimal_box {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ √12-3) :
    0 ≤ left t ∧ 0 ≤ right t ∧ left t ≤ 1/4 ∧ right t ≤ 1/4 ∧
    right t ≤ 15 * left t := by
  have ht' : t ≤ 1/2 := by linarith [root_props.2.1]
  have hz : (3+t)^2 ≤ 12 := by nlinarith [root_props.2.2]
  have hd : 0 < 3+t := by linarith
  unfold left right
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> nlinarith

theorem matched {t : ℝ} (ht : 0 ≤ t) :
    t * boundary t = slope t * t^2 ∧
    charge (left t) (right t) = slope t * t^2 := by
  have hd : 0 < 3+t := by linarith
  unfold boundary charge slope left right
  constructor <;> field_simp <;> ring

theorem charge_minimal {t A B : ℝ} (ht : 0 ≤ t) (hu : t ≤ √12-3)
    (ha : left t ≤ A) (hb : right t ≤ B) (hw : 2 ≤ 3+B-A) :
    charge (left t) (right t) ≤ charge A B := by
  obtain ⟨hl,hr,hl',hr',hrl⟩ := minimal_box ht hu
  have hsq : (left t)^2 + (right t)^2 ≤ 4*left t := by nlinarith
  have hf : 0 ≤ (3+B-A)*(A+left t)-((left t)^2+(right t)^2) := by
    nlinarith [mul_nonneg (show 0 ≤ 3+B-A-2 by linarith)
      (show 0 ≤ A+left t by linarith)]
  have h₁ := mul_nonneg (sub_nonneg.mpr ha) hf
  have h₂ := mul_nonneg (sub_nonneg.mpr hb)
    (show 0 ≤ (3+B-A)*(B+right t)+((left t)^2+(right t)^2) by
      have := mul_nonneg (show 0 ≤ 3+B-A by linarith)
        (show 0 ≤ B+right t by linarith)
      nlinarith)
  unfold charge
  linarith

/-- Use the incoming quadratic comparison at the initial boundary.
Elsewhere use both mismatches on each row. -/
theorem common {t A B L : ℝ} (ht : 0 ≤ t) (htL : t ≤ L) (hL : L ≤ √12-3)
    (ha : left t ≤ A) (hb : right t ≤ B) (hw : 2 ≤ 3+B-A) :
    slope L*t^2 ≤ t*boundary t ∧ slope L*t^2 ≤ charge A B := by
  have hh := mul_le_mul_of_nonneg_right (slope_anti ht htL hL) (sq_nonneg t)
  have hg := charge_minimal ht (htL.trans hL) ha hb hw
  rw [(matched ht).2] at hg
  rw [(matched ht).1]
  exact ⟨hh,hh.trans hg⟩

#print axioms root_props
#print axioms slope_root
#print axioms slope_anti
#print axioms minimal_box
#print axioms matched
#print axioms charge_minimal
#print axioms common

def base (H : ℝ) (j : ℕ) := (1/25:ℝ)^j*H
def net (a c : ℕ → ℝ) := ∑' j, max (a j - c j) 0
def profile (H S q : ℝ) := net (base H) (fun j => q^j * S)

private theorem base_sum (H : ℝ) : HasSum (base H) (25/24*H) := by
  have hh := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/25)
     (by norm_num)).mul_right H
  norm_num at hh
  exact hh

private theorem base_pos {H : ℝ} (hh : 0 ≤ H) (j : ℕ) : 0 ≤ base H j := by
  unfold base
  positivity

private theorem summable_net {H : ℝ} {a c : ℕ → ℝ} (hh : 0 ≤ H)
    (ha : ∀ j, a j ≤ base H j) (hc : ∀ j, 0 ≤ c j) :
    Summable fun j => max (a j - c j) 0 :=
  Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
    (fun j => max_le ((sub_le_self _ (hc j)).trans (ha j)) (base_pos hh j)) (base_sum H).summable

/-- Replacing the fast row by its geometric approximation costs at most
the sum of all discrepancies before cancellation. No summability of c is needed. -/
theorem geometric_gap {H : ℝ} {a c : ℕ → ℝ} (hh : 0 ≤ H)
    (ha : ∀ j, a j ≤ base H j) (hc : ∀ j, 0 ≤ c j)
    (hn : ∀ j, 0 ≤ a j) :
    0 ≤ net (base H) c - net a c ∧
    net (base H) c - net a c ≤ 25/24*H - ∑' j, a j := by
  have sb := (base_sum H).summable
  have sa : Summable a := Summable.of_nonneg_of_le hn ha sb
  have s₁ := summable_net hh (fun _ => le_rfl : ∀ j, base H j ≤ base H j) hc
  have s₂ := summable_net hh ha hc
  unfold net
  rw [← s₁.tsum_sub s₂, ← (base_sum H).tsum_eq, ← sb.tsum_sub sa]
  constructor
  · refine tsum_nonneg (fun j => sub_nonneg.mpr ?_)
    exact max_le_max (show a j - c j ≤ base H j - c j by linarith [ha j]) le_rfl
  · apply (s₁.sub s₂).tsum_le_tsum _ (sb.sub sa)
    intro j
    have h := ha j
    have ht := le_max_left (a j - c j) 0
    have hz := le_max_right (a j - c j) 0
    change max (base H j - c j) 0 - max (a j - c j) 0 ≤ base H j - a j
    rw [sub_le_iff_le_add]
    apply max_le <;> linarith

theorem endpoint (H S : ℝ) : profile H S (1/25) = 25/24*max (H-S) 0 := by
  unfold profile net
  rw [← (base_sum (max (H-S) 0)).tsum_eq]
  apply tsum_congr
  intro j
  unfold base
  rw [← mul_sub]
  rcases le_total H S with h|h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))
  · rw [max_eq_left (sub_nonneg.mpr h)]
    exact max_eq_left (mul_nonneg (by positivity) (sub_nonneg.mpr h))

theorem interval {H S : ℝ} {c : ℕ → ℝ} (hh : 0 ≤ H) (hs : 0 ≤ S)
    (hl : ∀ j, base S j ≤ c j) (hu : ∀ j, c j ≤ S) :
    profile H S 1 ≤ net (base H) c ∧ net (base H) c ≤ 25/24*max (H-S) 0 := by
  have sn (x : ℕ → ℝ) (h : ∀ j, 0 ≤ x j) := summable_net hh (fun _ => le_rfl : ∀ j, base H j ≤ base H j) h
  have hc := sn c (fun j => (base_pos hs j).trans (hl j))
  rw [← endpoint]
  unfold profile net
  constructor
  · refine (sn (fun j : ℕ => (1:ℝ)^j*S) (fun j => mul_nonneg (show (0:ℝ) ≤ (1:ℝ)^j by positivity) hs)).tsum_le_tsum ?_ hc
    intro j
    rw [one_pow,one_mul]
    exact max_le_max (by linarith [hu j]) le_rfl
  · refine hc.tsum_le_tsum ?_ (sn (base S) (base_pos hs))
    intro j
    exact max_le_max (show base H j - c j ≤ base H j - base S j by linarith [hl j]) le_rfl

/-- Every point between the two endpoints is realized by one geometric
cancellation profile. Its ratio is in the closed set of attainable limits. -/
theorem realized {H S b : ℝ} (hh : 0 ≤ H) (hs : 0 ≤ S)
    (hl : profile H S 1 ≤ b) (hu : b ≤ 25/24*max (H-S) 0) :
    ∃ q ∈ Set.Icc (1/25:ℝ) 1, profile H S q = b := by
  have hcont : ContinuousOn (profile H S) (Set.Icc (1/25:ℝ) 1) := by
    unfold profile net
    apply continuousOn_tsum
      (f:=fun j (x:ℝ) => max (base H j - x^j*S) 0)
      _ (base_sum H).summable
    · intro j x hx
      have hx' : 0 ≤ x := by linarith [hx.1]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (sub_le_self _ (by positivity)) (base_pos hh j)
    · intro j
      exact (continuous_const.sub ((continuous_id.pow j).mul continuous_const)).max
        continuous_const |>.continuousOn
  rw [← endpoint] at hu
  exact (intermediate_value_Icc' (by norm_num : (1/25:ℝ) ≤ 1) hcont) ⟨hl,hu⟩

#print axioms geometric_gap
#print axioms endpoint
#print axioms interval
#print axioms realized

/-- If the raw profiles are ordered, clipping them after subtracting the
same slow tail cannot increase the discrepancy. The lower raw approximation
may be negative far along the tail. -/
theorem clip_gap {H : ℝ} {low high c error : ℕ → ℝ} (hh : 0 ≤ H)
    (ha : ∀ j, high j ≤ base H j) (hc : ∀ j, 0 ≤ c j)
    (he : ∀ j, low j ≤ high j) (hd : ∀ j, high j - low j ≤ error j)
    (hs : Summable error) :
    0 ≤ net high c - net low c ∧ net high c - net low c ≤ ∑' j, error j := by
  have s₁ := summable_net hh ha hc
  have s₂ := summable_net hh (fun j => (he j).trans (ha j)) hc
  unfold net
  rw [← s₁.tsum_sub s₂]
  constructor
  · refine tsum_nonneg (fun j => sub_nonneg.mpr ?_)
    exact max_le_max (by linarith [he j]) le_rfl
  · apply (s₁.sub s₂).tsum_le_tsum _ hs
    intro j
    change max (high j - c j) 0 - max (low j - c j) 0 ≤ error j
    rw [sub_le_iff_le_add]
    have ht := le_max_left (low j - c j) 0
    have hz := le_max_right (low j - c j) 0
    apply max_le <;> linarith [he j, hd j]

/-- After removal of the positive exponential factor, these are the
numerators in the first three signed derivatives of
exp(-13s/12) * (5-exp(-s/2))^2 / 16. -/
theorem signs {w : ℝ} (h : 0 ≤ w) (h' : w ≤ 1) :
    0 < 25*13 - 10*19*w + 25*w^2 ∧
    0 < 25*13^2 - 10*19^2*w + 25^2*w^2 ∧
    0 < 25*13^3 - 10*19^3*w + 25^3*w^2 := by
  have hsq := sq_nonneg (1-w)
  have hx := mul_nonneg h (sub_nonneg.mpr h')
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem finite_discount {ι : Type*} (s : Finset ι) (p u d : ι → ℝ)
    {L : ℝ} (hl : 0 ≤ L)
    (hu : ∀ i ∈ s, 0 < u i)
    (hc : (∑ i ∈ s, slope L * u i * (d i)^2) ≤ ∑ i ∈ s, p i * d i) :
    (∑ i ∈ s, p i*d i) ≤ (1 / slope L) * ∑ i ∈ s, (p i)^2/u i := by
  have hpos : 0 < slope L := by unfold slope; positivity
  have hq (i : ι) (hi : i ∈ s) : 2*(p i*d i) ≤ slope L*u i*(d i)^2 +
        (1 / slope L) * ((p i)^2/u i) := by
    have hp := hu i hi
    field_simp
    nlinarith [sq_nonneg (slope L*u i*d i - p i)]
  have hs := sum_le_sum hq
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at hs
  linarith

#print axioms clip_gap
#print axioms signs
#print axioms finite_discount
end Filter75.Matching
