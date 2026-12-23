import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Uniform cancellation and concentration for a triangular family of banks.

Scale first-period masses and all suffix sums by 24 e N 25^N / κ. The local
rate variable is x = N(z − zc). A is the sequence of negative contributions
summed before netting, C that of positive contributions. Per-rate inputs to
the comparison are just the two scalar envelopes of the paper and the two
geometric majorants. Pole counts may vary freely with the horizon. -/

noncomputable section
namespace Filter74.Cancel
open Real Filter Topology Finset
set_option maxHeartbeats 1200000

/-- Unattenuated dimensionless peak, with the subcritical part set to zero. -/
def peak (x : ℝ) := max x 0 * exp (1 - x)

/-- Truncated quadratic distance from the maximizer. -/
def gap (x : ℝ) := min ((x-1)^2) 1

theorem peak_gap (x : ℝ) :
    gap x / 9 ≤ 1 - peak x ∧ 1 - peak x ≤ gap x := by
  by_cases hx : 0 ≤ x
  · unfold peak
    rw [max_eq_left hx]
    have hp := exp_pos (1-x)
    have hg : gap x * (x+1)^2 ≤ 9*(x-1)^2 := by
      unfold gap
      by_cases h : x ≤ 2
      · have hr : (x+1)^2 ≤ 9 := by nlinarith
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
          (by nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg (x-1))])
      · have hr : (x+1)^2 ≤ 9*(x-1)^2 := by nlinarith
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
          (by simpa using hr)
    have hc : (x+1)^2 ≤ 4 * exp (x-1) := by
      have h := add_one_le_exp ((x-1)/2)
      have hu := pow_le_pow_left₀ (by linarith) h 2
      rw [← exp_nat_mul] at hu
      norm_num at hu
      rw [show 2 * ((x-1)/2) = x-1 by ring] at hu
      linarith
    constructor
    · have hs : 0 ≤ 1 - gap x / 9 := by
        linarith [show gap x ≤ 1 from min_le_right _ _]
      have h : x ≤ (1 - gap x/9) * exp (x-1) := by
        linarith [mul_le_mul_of_nonneg_left hc hs]
      have hm := mul_le_mul_of_nonneg_right h hp.le
      rw [mul_assoc, ← exp_add, show x-1+(1-x) = 0 by ring, exp_zero] at hm
      linarith
    · exact le_min (by nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (1-x)) hx])
        (by nlinarith)
  · unfold peak gap
    rw [max_eq_right (le_of_not_ge hx), zero_mul, min_eq_right (by nlinarith : (1:ℝ) ≤ (x-1)^2)]
    norm_num

/-- Direct comparison with a pole's actual attenuated contribution. -/
theorem score_gap {n x y : ℝ} (hn : 0 < n)
    (hl : peak x * exp (-2*x/n) ≤ y) (hu : y ≤ peak x) :
    gap x / 9 ≤ 1-y ∧ 1-y ≤ gap x + 4/n := by
  obtain ⟨h₁,h₂⟩ := peak_gap x
  refine ⟨by linarith, ?_⟩
  have hp : 0 ≤ peak x := mul_nonneg (le_max_right _ _) (exp_pos _).le
  have hg : 0 ≤ gap x := le_min (sq_nonneg _) zero_le_one
  have hy : 0 ≤ y := (mul_nonneg hp (exp_pos _).le).trans hl
  by_cases hb : x ≤ 2
  · have hh : peak x * (2*x) ≤ 4 := by nlinarith
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-2*x/n)) hp
    rw [mul_add, ← mul_div_assoc] at he
    linarith [div_le_div_of_nonneg_right hh hn.le,
      show peak x * (-2*x) / n = -(peak x * (2*x) / n) by ring]
  · have ht : gap x = 1 := min_eq_right (by nlinarith)
    linarith [show 0 ≤ 4/n by positivity]

/-- Net negative mass after mixing the two signs period by period. -/
def net (a c : ℕ → ℝ) := ∑' j, max (a j - c j) 0

/-- No summability assumption on the slow contribution is needed. -/
theorem cancellation {a c : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (hc : ∀ j, 0 ≤ c j)
    (hgeom : ∀ j, a j ≤ (1/25:ℝ)^j * a 0) (hslow : ∀ j, c j ≤ c 0) :
    a 0 ≤ ∑' j, a j ∧ (∑' j, a j) ≤ (25/24) * a 0 ∧
    min (a 0) (c 0) ≤ (∑' j, a j) - net a c ∧
    (∑' j, a j) - net a c ≤ (5/4) * √(a 0 * c 0) := by
  have ha0 := ha 0
  have hc0 := hc 0
  have ga := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/25)
     (by norm_num)).mul_right (a 0)
  have gm := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/5)
     (by norm_num)).mul_right (√(a 0 * c 0))
  have sa : Summable a := Summable.of_nonneg_of_le ha hgeom ga.summable
  have hm (j : ℕ) : min (a j) (c j) ≤ (1/5:ℝ)^j * √(a 0 * c 0) := by
    have hm' : (min (a j) (c j))^2 ≤ a j * c j := by
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
        (le_min (ha j) (hc j)) (ha j)
    have hi := mul_le_mul (hgeom j) (hslow j) (hc j) ((ha j).trans (hgeom j))
    have ht : ((1/5:ℝ)^j * √(a 0 * c 0))^2 =
        (1/25:ℝ)^j * a 0 * c 0 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, sq_sqrt (mul_nonneg ha0 hc0)]
      ring
    exact le_of_sq_le_sq (hm'.trans (hi.trans_eq ht.symm)) (by positivity)
  have sn : Summable fun j => max (a j - c j) 0 :=
    Summable.of_nonneg_of_le (fun j => le_max_right _ _)
      (fun j => max_le (sub_le_self _ (hc j)) (ha j)) sa
  have sm : Summable fun j => min (a j) (c j) :=
    Summable.of_nonneg_of_le (fun j => le_min (ha j) (hc j)) hm gm.summable
  have he : (∑' j, a j) - net a c = ∑' j, min (a j) (c j) := by
    unfold net
    rw [← sa.tsum_sub sn]
    apply tsum_congr
    intro j
    rcases le_total (a j) (c j) with hj|hj
    · rw [min_eq_left hj, max_eq_right (sub_nonpos.mpr hj), sub_zero]
    · rw [min_eq_right hj, max_eq_left (sub_nonneg.mpr hj), sub_sub_cancel]
  rw [he]
  refine ⟨sa.le_tsum 0 (fun j _ => ha j), ?_, sm.le_tsum 0 (fun j _ => le_min (ha j) (hc j)), ?_⟩
  · have h := sa.tsum_le_tsum hgeom ga.summable
    rw [ga.tsum_eq] at h
    norm_num at h
    exact h
  · have h := sm.tsum_le_tsum hm gm.summable
    rw [gm.tsum_eq] at h
    norm_num at h
    exact h

/-- Mass at scaled distance at least ε from the critical maximizer. -/
def outside {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (ε : ℝ) : ℝ :=
  ∑ i ∈ s, if ε ≤ |x i - 1| then w i else 0

/-- Normalized instantaneous quantitative criterion, valid even for one row. -/
theorem row {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) (a c : ℕ → ℝ)
    {n ε : ℝ} (hn : 0 < n) (he : 0 < ε)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hu : ∑ i ∈ s, w i = 1)
    (hl : ∀ i ∈ s, peak (x i) * exp (-2*x i/n) ≤ y i)
    (hy : ∀ i ∈ s, y i ≤ peak (x i))
    (ha : ∀ j, 0 ≤ a j) (hc : ∀ j, 0 ≤ c j)
    (hgeom : ∀ j, a j ≤ (1/25:ℝ)^j * a 0) (hslow : ∀ j, c j ≤ c 0)
    (hoff : (∑' j, a j) = ∑ i ∈ s, w i * y i) :
    0 ≤ outside s w x ε ∧
    outside s w x ε * (min (ε^2) 1 / 9) ≤ 1 - net a c ∧
    min (24 * net a c / 25) (c 0) ≤ 1 - net a c ∧
    1 - net a c ≤ outside s w x ε + ε^2 + 4/n + 5/4 * √(c 0) := by
  obtain ⟨hle,hge,hmin,hsq⟩ := cancellation ha hc hgeom hslow
  have hp : 0 ≤ outside s w x ε := by
    apply sum_nonneg
    intro i hi
    split
    · exact hw i hi
    · exact le_rfl
  have heq : 1 - (∑' j, a j) = ∑ i ∈ s, w i * (1 - y i) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hu, hoff]
  have low : outside s w x ε * (min (ε^2) 1 / 9) ≤ 1 - (∑' j, a j) := by
    rw [heq, outside, sum_mul]
    apply sum_le_sum
    intro i hi
    have hd := (score_gap hn (hl i hi) (hy i hi)).1
    split
    · rename_i hf
      apply mul_le_mul_of_nonneg_left _ (hw i hi)
      have hh := pow_le_pow_left₀ he.le hf 2
      rw [sq_abs] at hh
      exact le_trans (div_le_div_of_nonneg_right (min_le_min hh le_rfl) (by norm_num)) hd
    · rw [zero_mul]
      exact mul_nonneg (hw i hi) (le_trans (by unfold gap; positivity) hd)
  have high : 1 - (∑' j, a j) ≤ outside s w x ε + ε^2 + 4/n := by
    rw [heq, outside]
    have eq : ε^2 = ∑ i ∈ s, w i * ε^2 := by rw [← sum_mul, hu, one_mul]
    have eq' : 4/n = ∑ i ∈ s, w i * (4/n) := by rw [← sum_mul, hu, one_mul]
    rw [eq, eq', ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hd := mul_le_mul_of_nonneg_left (score_gap hn (hl i hi) (hy i hi)).2 (hw i hi)
    split
    · have hg : gap (x i) ≤ 1 := min_le_right _ _
      linarith [mul_le_mul_of_nonneg_left hg (hw i hi), mul_nonneg (hw i hi) (sq_nonneg ε)]
    · rename_i hf
      have hh := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_ge hf) 2
      rw [sq_abs] at hh
      have hg : gap (x i) ≤ ε^2 := le_trans (min_le_left _ _) hh
      linarith [mul_le_mul_of_nonneg_left hg (hw i hi)]
  have hp' : 0 ≤ outside s w x ε * (min (ε^2) 1 / 9) := by positivity
  have hm : 0 ≤ min (a 0) (c 0) := le_min (ha 0) (hc 0)
  refine ⟨hp, by linarith, ?_, ?_⟩
  · exact (min_le_min (by linarith : 24 * net a c / 25 ≤ a 0) le_rfl).trans
      (by linarith)
  · have hs := sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith : a 0 ≤ 1) (hc 0))
    rw [one_mul] at hs
    linarith

/-- N.2 with all masses normalized so the sharp target value is 1.
The rate sets may vary, with no cardinality bound. -/
theorem criterion {ι : Type*} (s : ℕ → Finset ι) (w x y : ℕ → ι → ℝ)
    (a c : ℕ → ℕ → ℝ)
    (hw : ∀ n, ∀ i ∈ s n, 0 ≤ w n i) (hu : ∀ n, ∑ i ∈ s n, w n i = 1)
    (hl : ∀ n > 0, ∀ i ∈ s n, peak (x n i) * exp (-2*x n i/n) ≤ y n i)
    (hy : ∀ n > 0, ∀ i ∈ s n, y n i ≤ peak (x n i))
    (ha : ∀ n j, 0 ≤ a n j) (hc : ∀ n j, 0 ≤ c n j)
    (hgeom : ∀ n j, a n j ≤ (1/25:ℝ)^j * a n 0) (hslow : ∀ n j, c n j ≤ c n 0)
    (hoff : ∀ n > 0, (∑' j, a n j) = ∑ i ∈ s n, w n i * y n i) :
    Tendsto (fun n => net (a n) (c n)) atTop (𝓝 1) ↔
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => outside (s n) (w n) (x n) ε) atTop (𝓝 0)) ∧
    Tendsto (fun n => c n 0) atTop (𝓝 0) := by
  have R (n : ℕ) (hn : 0 < n) (ε : ℝ) (he : 0 < ε) :=
    row (s n) (w n) (x n) (y n) (a n) (c n)
      (show (0:ℝ) < n by exact_mod_cast hn) he
      (hw n) (hu n) (hl n hn) (hy n hn) (ha n) (hc n) (hgeom n) (hslow n) (hoff n hn)
  constructor
  · intro ht
    constructor
    · intro ε he
      rw [Metric.tendsto_nhds]
      intro δ hd
      have hp : 0 < min (ε^2) 1 / 9 := by positivity
      filter_upwards [eventually_gt_atTop (0:ℕ),
        (tendsto_order.mp ht).1 (1-δ*(min (ε^2) 1/9)) (by nlinarith)] with n hn hn'
      obtain ⟨h₀,h₁,-,-⟩ := R n hn ε he
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]
      apply lt_of_mul_lt_mul_right _ hp.le
      change 1 - δ * _ < net (a n) (c n) at hn'
      linarith
    · rw [Metric.tendsto_nhds]
      intro δ hd
      filter_upwards [eventually_gt_atTop (0:ℕ),
        (tendsto_order.mp ht).1 (1-δ) (by linarith),
        (tendsto_order.mp ht).1 (3/4) (by norm_num)] with n hn hn' hn''
      obtain ⟨-,-,hmin,-⟩ := R n hn 1 one_pos
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hc n 0)]
      change 1-δ < net (a n) (c n) at hn'
      change 3/4 < net (a n) (c n) at hn''
      rcases min_le_iff.mp hmin with hs|hs <;> linarith
  · rintro ⟨ht,hc₀⟩
    rw [Metric.tendsto_nhds]
    intro δ hd
    have he : 0 < √(δ/2) := sqrt_pos.2 (by positivity)
    have hl₁ := ht _ he
    have hl₂ := tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)
    have hl₃ := hc₀.sqrt
    rw [sqrt_zero] at hl₃
    filter_upwards [eventually_gt_atTop (0:ℕ),
      (tendsto_order.mp hl₁).2 (δ/8) (by positivity),
      (tendsto_order.mp hl₂).2 (δ/8) (by positivity),
      (tendsto_order.mp hl₃).2 (δ/8) (by positivity)] with n hn h₁ h₂ h₃
    obtain ⟨hp,hlo,-,hhi⟩ := R n hn _ he
    have hr := sq_sqrt (show 0 ≤ δ/2 by positivity)
    rw [hr] at hhi
    have he' : 0 ≤ min (√(δ/2)^2) 1 / 9 := by positivity
    rw [Real.dist_eq, abs_lt]
    change outside (s n) (w n) (x n) √(δ/2) < δ/8 at h₁
    change 4 / (n:ℝ) < δ/8 at h₂
    change √(c n 0) < δ/8 at h₃
    constructor <;> linarith [mul_nonneg hp he']

/-! One-boundary discount. For the difference kernel K and input H write
F = K H' − K' H. On every common subpiece, K is affine and H quadratic.
The following finite identities use the polynomial traces directly. -/

def flux (k k' h h' : ℝ) := k * h' - k' * h

/-- Exact increment on one subpiece of width ℓ and curvature difference r.
A jump b of the coefficient means a jump −b in the kernel derivative. -/
theorem piece (k k' h h' ℓ r b : ℝ) :
    flux (k+ℓ*k') (k'-b) (h+ℓ*h'+r*ℓ^2/2) (h'+r*ℓ) - flux k k' h h' =
    r*ℓ*(k+(k+ℓ*k'))/2 + b*(h+ℓ*h'+r*ℓ^2/2) := by
  unfold flux
  ring

/-- The cell starts at U and ends at the next U. Index i runs over
all common subpieces. The last term of each increment includes any jump
at the right endpoint, hence no jump needs counting at the starting U. -/
theorem cell {n : ℕ} (k v h w ℓ r b : ℕ → ℝ)
    (hk : ∀ i < n, k (i+1) = k i + ℓ i * v i)
    (hv : ∀ i < n, v (i+1) = v i - b i)
    (hh : ∀ i < n, h (i+1) = h i + ℓ i*w i + r i * (ℓ i)^2/2)
    (hw : ∀ i < n, w (i+1) = w i + r i*ℓ i)
    (h0 : h 0 = 0) (hn : h n = 0) :
    k n * w n - k 0 * w 0 =
    (∑ i ∈ range n, r i * ℓ i * (k i + k (i+1))/2) +
    (∑ i ∈ range n, b i * h (i+1)) := by
  let f (j : ℕ) := flux (k j) (v j) (h j) (w j)
  have hm : k n * w n - k 0 * w 0 = f n - f 0 := by simp [f, flux, hn, h0]
  rw [hm, ← sum_range_sub, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have ht := mem_range.mp hi
  unfold f
  rw [hk i ht, hv i ht, hh i ht, hw i ht]
  exact piece _ _ _ _ _ _ _

theorem jump_lower {β β₀ d p : ℝ} (hd : 0 ≤ d) (hs : β*d ≤ 0)
    (hp : -β₀ ≤ p) : -(p*d) ≤ (β-β₀)*(-d) := by
  linarith [mul_le_mul_of_nonneg_right hp hd]

/-- For positive depression, the right mismatch width t is at least d/2.
Its two kernel values on the right-switch endpoints are bounded below
after the sign change of curvature, by the quadratic comparison. -/
theorem mismatch {u d t b k₁ k₂ : ℝ} (hu : 0 < u) (hd : 0 ≤ d)
    (ht : d/2 ≤ t) (hb : 79/100 ≤ b)
    (hs : u*t*(b-t)/2 ≤ k₁) (hr : u*t*(3/2+t)/2 ≤ k₂) :
    u*d^2/4 ≤ t*(k₁+k₂) := by
  have hp : 0 ≤ t := by linarith
  have hk : u*t ≤ k₁+k₂ := by
    linarith [mul_nonneg (mul_nonneg hu.le hp) (show 0 ≤ b - 1/2 by linarith)]
  have ht' : d^2/4 ≤ t^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left ht' hu.le, mul_le_mul_of_nonneg_left hk hp]

/-- Partial-sum estimate with terminal flux visible. The sequences begin
at the first forced positive depression. Only the starting boundary needs
the signed comparison F₀ ≥ u₀ d₀²/4. -/
theorem partial_discount (p u d F : ℕ → ℝ)
    (hu : ∀ j, 0 < u j)
    (h₀ : u 0 * (d 0)^2/4 ≤ F 0)
    (hc : ∀ j, u (j+1)*(d (j+1))^2/4 - p j*d j ≤ F (j+1) - F j)
    (n : ℕ) :
    (∑ j ∈ range n, p j*d j) ≤ 4*(∑ j ∈ range n, (p j)^2/u j) +
      F n - u n * (d n)^2/4 := by
  induction n with
  | zero => simpa using sub_nonneg.mpr h₀
  | succ n ih =>
    have h : 2 * (p n*d n) ≤ u n*(d n)^2/4 + 4*((p n)^2/u n) := by
      have hu' := hu n
      field_simp
      nlinarith [sq_nonneg (u n*d n-4*p n)]
    rw [sum_range_succ, sum_range_succ]
    linarith [hc n]

/-- Passage to the infinite suffix. No convergence of the two sides
of an infinite integration by parts has to be assumed. -/
theorem suffix_discount (p u d F : ℕ → ℝ)
    (hu : ∀ j, 0 < u j) (hp : ∀ j, 0 ≤ p j*d j)
    (h₀ : u 0 * (d 0)^2/4 ≤ F 0)
    (hc : ∀ j, u (j+1)*(d (j+1))^2/4 - p j*d j ≤ F (j+1) - F j)
    (hF : Tendsto F atTop (𝓝 0))
    (hs : Summable fun j => (p j)^2/u j) :
    (Summable fun j => p j*d j) ∧ (∑' j, p j*d j) ≤ 4*(∑' j, (p j)^2/u j) := by
  have hi (n : ℕ) : (∑ j ∈ range n, p j*d j) ≤
      4*(∑ j ∈ range n, (p j)^2/u j) + F n := by
    linarith [partial_discount p u d F hu h₀ hc n, mul_nonneg (hu n).le (sq_nonneg (d n))]
  have ht := (hs.hasSum.tendsto_sum_nat.const_mul 4).add hF
  rw [add_zero] at ht
  obtain ⟨M,hM⟩ := ht.bddAbove_range
  have hsum := summable_of_sum_range_le hp (fun n => (hi n).trans (hM (Set.mem_range_self n)))
  exact ⟨hsum, le_of_tendsto_of_tendsto' hsum.hasSum.tendsto_sum_nat ht hi⟩

#print axioms peak_gap
#print axioms score_gap
#print axioms cancellation
#print axioms row
#print axioms criterion
#print axioms piece
#print axioms cell
#print axioms jump_lower
#print axioms mismatch
#print axioms partial_discount
#print axioms suffix_discount
end Filter74.Cancel

