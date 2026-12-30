import Cap
import Moments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum


/-!
The actual clamped septic, translated hat integrals, uniform cap offset,
exponential tail, aggregate moment bounds and summable assembly loss.
The density multiplier a is the gain times its positive rate l.
-/
namespace Periodic.Taper
noncomputable section
set_option maxHeartbeats 1200000
variable {ι : Type*}

/-- A polynomial factor of the septic in terms of the distance to the right endpoint. -/
def factor (v : ℝ) := 1 + 4*v + 10*v^2 + 20*v^3

def shape (v : ℝ) := v^4 * factor (1-v)

def level (v : ℝ) := min 1 (max 0 v)

def cut (v : ℝ) := shape (level v)

theorem septic (x : ℝ) : shape x = 35*x^4-84*x^5+70*x^6-20*x^7 := by
  unfold shape factor
  ring

/-- Expand over the nonnegative gaps x, y−x, 1−y. -/
theorem shape_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) : shape x ≤ shape y := by
  have a : 0 ≤ y-x := sub_nonneg.mpr h
  have b : 0 ≤ 1-y := sub_nonneg.mpr hy
  let d := y-x
  let w := 1-y
  have iden : shape y - shape x =
      d * (x^3 * (140*w^3+210*w^2*d+140*w*d^2+35*d^3)
        + x^2*d * (210*w^3+210*w^2*d+105*w*d^2+21*d^3)
        + x*d^2 * (140*w^3+105*w^2*d+42*w*d^2+7*d^3)
        + d^3 * (35*w^3+21*w^2*d+7*w*d^2+d^3)) := by
    rw [septic, septic]
    dsimp [w,d]
    ring
  apply sub_nonneg.mp
  rw [iden]
  dsimp [w,d]
  positivity

theorem level_mem (x : ℝ) : 0 ≤ level x ∧ level x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem level_mono : Monotone level := by
  intro x y h
  exact min_le_min le_rfl (max_le_max le_rfl h)

theorem cut_mono : Monotone cut := by
  intro x y h
  exact shape_mono (level_mem x).1 (level_mono h) (level_mem y).2

theorem before {x : ℝ} (h : x ≤ 0) : cut x = 0 := by
  simp [cut,level,shape,max_eq_left h]

theorem after {x : ℝ} (h : 1 ≤ x) : cut x = 1 := by
  have hx : 0 ≤ x := zero_le_one.trans h
  simp [cut,level,shape,factor,max_eq_right hx,min_eq_left h]

theorem cut_mem (x : ℝ) : 0 ≤ cut x ∧ cut x ≤ 1 :=
  ⟨by
    have u := (level_mem x).2
    unfold cut shape factor
    have v : 0 ≤ 1 - level x := sub_nonneg.mpr u
    positivity,
   by
    calc
      cut x ≤ shape 1 := shape_mono (level_mem x).1 (level_mem x).2 le_rfl
      _ = 1 := by norm_num [shape,factor]⟩

theorem factor_mono {x y : ℝ} (h : x ≤ y) (hx : 0 ≤ x) : factor x ≤ factor y := by
  unfold factor
  gcongr

theorem cut_fourth {x : ℝ} (hx : 0 ≤ x) : cut x ≤ 35*x^4 := by
  have hl : level x ≤ x := by simp [level,max_eq_right hx]
  have hp := (level_mem x).1
  have hu := sub_nonneg.mpr (level_mem x).2
  calc
    cut x ≤ x^4 * factor 1 := mul_le_mul (pow_le_pow_left₀ hp hl 4)
      (factor_mono (sub_le_self 1 hp) hu) (by unfold factor; positivity) (by positivity)
    _ = 35 * x^4 := by unfold factor;ring

theorem four_fifths {x y : ℝ} (hx : 0 ≤ x) (h : 4/5*x ≤ y) :
    (4/5:ℝ)^4 * cut x ≤ cut y := by
  have hx' : 0 ≤ 4/5*x := by positivity
  have hl := (level_mem x).1
  have hr := sub_nonneg.mpr (level_mem x).2
  have hsmall : 4/5*level x ≤ level (4/5*x) := by
    unfold level
    rw [max_eq_right hx',max_eq_right hx]
    exact le_min (by linarith [min_le_left (1:ℝ) x]) (by linarith [min_le_right (1:ℝ) x])
  have hbig := level_mono (show (4:ℝ)/5*x ≤ x by linarith)
  apply le_trans _ (cut_mono h)
  calc
    (4/5:ℝ)^4 * cut x = (4/5*level x)^4 * factor (1-level x) := by
      unfold cut shape
      ring
    _ ≤ cut (4/5*x) := mul_le_mul (pow_le_pow_left₀ (by positivity) hsmall 4)
      (factor_mono (sub_le_sub_left hbig 1) hr) (by unfold factor; positivity) (by positivity)

def density (a l k x : ℝ) := a * Real.exp (-(l*x)) * cut ((x-4*k)/k)

theorem density_nn {a : ℝ} (ha : 0 ≤ a) (l k x : ℝ) : 0 ≤ density a l k x :=
  mul_nonneg (mul_nonneg ha (Real.exp_pos _).le) (cut_mem _).1

theorem density_zero {k x : ℝ} (hk : 0 < k) (hx : x ≤ 4*k) (a l : ℝ) :
    density a l k x = 0 := by
  rw [density,before (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hk.le),mul_zero]

theorem density_half {a l k j x : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    (hk : 0 < k) (hj : 4*k+10 ≤ j) (h1 : j-2 ≤ x) (h2 : x ≤ j+2) :
    3 * density a l k j ≤ 16 * density a l k x := by
  have hc := four_fifths (show 0 ≤ (j-4*k)/k by
    exact div_nonneg (by linarith) hk.le) (show 4/5*((j-4*k)/k) ≤ (x-4*k)/k by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hk.le)
  have hq : (1/2:ℝ) ≤ Real.exp (-(l*x) - (-(l*j))) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith
  have he : 1/2 * Real.exp (-(l*j)) ≤ Real.exp (-(l*x)) := by
    have h := mul_le_mul_of_nonneg_right hq (Real.exp_pos (-(l*j))).le
    rwa [← Real.exp_add,sub_add_cancel] at h
  have u := mul_le_mul (mul_le_mul_of_nonneg_left he ha) hc
    (mul_nonneg (by norm_num) (cut_mem _).1) (mul_nonneg ha (Real.exp_pos _).le)
  have v := density_nn ha l k j
  unfold density at v ⊢
  linarith

/-- The hat integral in local coordinates, split at its node. -/
def mass (p : ℝ → ℝ) (c : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, t*p (c-1+t)+(1-t)*p (c+t)

theorem density_cont (a l k : ℝ) : Continuous (density a l k) := by
  unfold density cut shape factor level
  fun_prop

theorem mass_floor {p : ℝ → ℝ} (hp : Continuous p) {c b : ℝ}
    (h : ∀ x, c-1 ≤ x → x ≤ c+1 → b ≤ p x) : b ≤ mass p c := by
  have hc : Continuous (fun t : ℝ => t*p (c-1+t)+(1-t)*p (c+t)) := by fun_prop
  calc
    b = ∫ _ : ℝ in (0:ℝ)..1, b := by simp
    _ ≤ mass p c := by
      apply intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)
      intro t ht
      rcases ht with ⟨h0,h1⟩
      have L := mul_le_mul_of_nonneg_left (h (c-1+t) (by linarith) (by linarith)) h0
      have R := mul_le_mul_of_nonneg_left (h (c+t) (by linarith) (by linarith)) (sub_nonneg.mpr h1)
      linarith

def samples (a l k : ℝ) (j : ℕ) := density a l k j
def hats (a l k : ℝ) (j : ℕ) := mass (density a l k) j
def heights (a l k : ℝ) := Cap.tail (samples a l k) (hats a l k)

theorem hats_nn {a : ℝ} (ha : 0 ≤ a) (l k : ℝ) (j : ℕ) : 0 ≤ hats a l k j :=
  mass_floor (density_cont a l k) (fun x _ _ => density_nn ha l k x)

theorem height_box {a : ℝ} (ha : 0 ≤ a) (l k : ℝ) (j : ℕ) :
    0 ≤ heights a l k j ∧ heights a l k j ≤ 3/32 * samples a l k j :=
  ⟨Cap.nonneg (density_nn ha l k _) (hats_nn ha l k _) (hats_nn ha l k _), min_le_left _ _⟩

theorem slow_cap {a l k : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    (hk : 0 < k) {j : ℕ} (hj : 4*k+10 ≤ (j:ℝ)) :
    heights a l k j = 3/32 * samples a l k j := by
  have hc (i : ℕ) (h1 : (j:ℝ)-1 ≤ i) (h2 : (i:ℝ) ≤ j+1) :
      3 * samples a l k j ≤ 16 * hats a l k i := by
    have h : 3/16 * samples a l k j ≤ hats a l k i := by
      apply mass_floor (density_cont a l k)
      intro x hx hy
      unfold samples
      linarith [density_half ha hl hu hk hj (show (j:ℝ)-2 ≤ x by linarith) (by linarith)]
    linarith
  have j1 : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith)
  exact Cap.capped (hc (j-1) (by rw [Nat.cast_sub j1, Nat.cast_one])
    (by rw [Nat.cast_sub j1, Nat.cast_one];linarith))
    (hc (j+1) (by rw [Nat.cast_add, Nat.cast_one];linarith) (by rw [Nat.cast_add,Nat.cast_one]))

theorem cut_lower {x y t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : t*x ≤ y) :
    t^4 * cut x ≤ cut y := by
  have hx' : 0 ≤ t*x := mul_nonneg ht hx
  have hl := (level_mem x).1
  have hr := sub_nonneg.mpr (level_mem x).2
  have hsmall : t*level x ≤ level (t*x) := by
    unfold level
    rw [max_eq_right hx',max_eq_right hx]
    exact le_min (mul_le_one₀ ht1 (le_min zero_le_one hx) (min_le_left _ _))
      (mul_le_mul_of_nonneg_left (min_le_right (1:ℝ) x) ht)
  have hbig := level_mono (mul_le_of_le_one_left hx ht1)
  apply le_trans _ (cut_mono h)
  calc
    t^4 * cut x = (t*level x)^4 * factor (1-level x) := by
      unfold cut shape
      ring
    _ ≤ cut (t*x) := mul_le_mul (pow_le_pow_left₀ (by positivity) hsmall 4)
      (factor_mono (sub_le_sub_left hbig 1) hr) (by unfold factor; positivity) (by positivity)

/-- Affine support at the left hat's barycenter. -/
theorem fourth_tangent (u : ℝ) : (32/27:ℝ)*u-16/27 ≤ u^4 := by
  have h := mul_nonneg (sq_nonneg (u-2/3)) (show 0 ≤ (u+2/3)^2 + 8/9 by positivity)
  linarith

theorem left_point {a l k j x : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l)
    (hk : 0 < k) (hj : 4*k+3 ≤ j) (h1 : j-2 ≤ x) (h2 : x ≤ j) :
    (32/27*(1-(j-x)/3)-16/27) * density a l k j ≤ density a l k x := by
  let t := 1-(j-x)/3
  have hp : 0 ≤ (j-4*k)/k := div_nonneg (by linarith) hk.le
  have ht : 0 ≤ t := by dsimp [t];linarith
  have hq : t ≤ 1 := by dsimp [t];linarith
  have hz : t*((j-4*k)/k) ≤ (x-4*k)/k := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hk.le
    dsimp [t]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hj)]
  have hm : Real.exp (-(l*j)) ≤ Real.exp (-(l*x)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left h2 hl))
  calc
    _ ≤ t^4 * density a l k j := mul_le_mul_of_nonneg_right (fourth_tangent _) (density_nn ha l k j)
    _ = (a * Real.exp (-(l*j))) * (t^4 * cut ((j-4*k)/k)) := by unfold density; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hm ha) (cut_lower hp ht hq hz)
      (mul_nonneg (by positivity) (cut_mem _).1) (mul_nonneg ha (Real.exp_pos _).le)

theorem left_hat {a l k j : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hk : 0 < k) (hj : 4*k+3 ≤ j) :
    16/81 * density a l k j ≤ mass (density a l k) (j-1) := by
  have hp := density_cont a l k
  have hc : Continuous (fun t : ℝ => t*density a l k (j-1-1+t)+(1-t)*density a l k (j-1+t)) := by
    fun_prop
  calc
    _ = ∫ _ : ℝ in (0:ℝ)..1, 16/81 * density a l k j := by simp
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on zero_le_one (continuous_const.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)
      intro t ht
      rcases ht with ⟨h0,h1⟩
      have L := mul_le_mul_of_nonneg_left (left_point ha hl hk hj
        (show j-2 ≤ j-1-1+t by linarith) (by linarith)) h0
      have R := mul_le_mul_of_nonneg_left (left_point ha hl hk hj
        (show j-2 ≤ j-1+t by linarith) (by linarith)) (sub_nonneg.mpr h1)
      linarith

theorem right_hat {a l k j : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    (hk : 0 < k) : 1/2 * density a l k j ≤ mass (density a l k) (j+1) := by
  apply mass_floor (density_cont a l k)
  intro x h1 h2
  have hc := cut_mono (div_le_div_of_nonneg_right (show j-4*k ≤ x-4*k by linarith) hk.le)
  have hq : (1/2:ℝ) ≤ Real.exp (-(l*x) - (-(l*j))) := by
    apply le_trans _ (Real.add_one_le_exp _)
    nlinarith
  have he : 1/2 * Real.exp (-(l*j)) ≤ Real.exp (-(l*x)) := by
    have h := mul_le_mul_of_nonneg_right hq (Real.exp_pos (-(l*j))).le
    rwa [← Real.exp_add,sub_add_cancel] at h
  have u := mul_le_mul (mul_le_mul_of_nonneg_left he ha) hc (cut_mem _).1
    (mul_nonneg ha (Real.exp_pos _).le)
  unfold density
  linarith

theorem sharp_cap {a l k : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hu : l ≤ 1/4)
    (hk : 0 < k) {j : ℕ} (hj : 4*k+3 ≤ (j:ℝ)) :
    heights a l k j = 3/32 * samples a l k j := by
  have j1 : 1 ≤ j := by exact_mod_cast (show (1:ℝ) ≤ j by linarith)
  unfold heights Cap.tail hats samples
  rw [Nat.cast_sub j1,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  have h := density_nn ha l k j
  exact Cap.capped (by linarith [left_hat ha hl hk hj])
    (by linarith [right_hat ha hl hu hk (j := j)])

theorem density_geometric {k x : ℝ} (hk : 0 < k) (hx : 5*k ≤ x) (a l : ℝ) :
    density a l k (x+1) = Real.exp (-l) * density a l k x := by
  have h : 1 ≤ (x-4*k)/k := by rw [le_div_iff₀ hk]; linarith
  have g : 1 ≤ (x+1-4*k)/k := by rw [le_div_iff₀ hk]; linarith
  rw [density,density,after h,after g,show -(l*(x+1)) = -l + -(l*x) by ring,Real.exp_add]
  ring

theorem mass_geometric {k c : ℝ} (hk : 0 < k) (hc : 5*k+1 ≤ c) (a l : ℝ) :
    mass (density a l k) (c+1) = Real.exp (-l) * mass (density a l k) c := by
  unfold mass
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ht0 := ht.1
  dsimp only
  rw [show c+1-1+t = c-1+t+1 by ring, show c+1+t = c+t+1 by ring,
      density_geometric hk (show 5*k ≤ c-1+t by linarith), density_geometric hk (show 5*k ≤ c+t by linarith)]
  ring

theorem tail_geometric {k : ℕ} (hk : 1 ≤ k) (a l : ℝ) (j : ℕ) (hj : 5*k+3 ≤ j) :
    Cap.tap (samples a l k) (hats a l k) (j+1) =
      Real.exp (-l) * Cap.tap (samples a l k) (hats a l k) j := by
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  apply Cap.geometric (N := 5*k+1) (Real.exp_pos (-l)).le (samples a l k) (hats a l k) _ _ j (by omega)
  · intro n hn
    have hn' : 5*(k:ℝ)+1 ≤ n := by exact_mod_cast hn
    unfold samples
    rw [Nat.cast_add,Nat.cast_one,density_geometric hp (by linarith : 5*(k:ℝ) ≤ n)]
  · intro n hn
    have hn' : 5*(k:ℝ)+1 ≤ n := by exact_mod_cast hn
    unfold hats
    rw [Nat.cast_add,Nat.cast_one,mass_geometric hp hn']

def scale (a l : ℝ) := a / (Real.exp l - 1)
def constant (α : ℝ) := 3/32 * (35 * 2^4 + 24 / α^4)
def slow (α a l : ℝ) (j : ℕ) := if l ≤ α then a * Real.exp (-(l*j)) else 0
def ideal (α a l k : ℝ) (j : ℕ) := 3/32 * cut (((j:ℝ)-4*k)/k) * slow α a l j
def residual (α a l k : ℝ) (j : ℕ) := heights a l k j - ideal α a l k j


def bank (s : Finset ι) (a l : ι → ℝ) (k : ℝ) (j : ℕ) :=
  ∑ i ∈ s, heights (a i) (l i) k j

def slowBank (s : Finset ι) (a l : ι → ℝ) (α : ℝ) (j : ℕ) :=
  ∑ i ∈ s, slow α (a i) (l i) j

def bankError (s : Finset ι) (a l : ι → ℝ) (α k : ℝ) (j : ℕ) :=
  bank s a l k j - 3/32 * cut (((j:ℝ)-4*k)/k) * slowBank s a l α j

def pure (a l : ℝ) (n : ℕ) := a * Real.exp (-(l*n))
def gram (a l : ℝ) (n : ℕ) := a * Real.exp (-(l*((n:ℝ)+1)))

theorem pure_sum (a : ℝ) {l : ℝ} (hl : 0 < l) :
    HasSum (pure a l) (a * (1-Real.exp (-l))⁻¹) := by
  have he : Real.exp (-l) < 1 := by
    rw [← Real.exp_zero,Real.exp_lt_exp]
    linarith
  apply ((hasSum_geometric_of_lt_one (Real.exp_pos _).le he).mul_left a).congr_fun
  intro n
  rw [pure,← Real.exp_nat_mul,show -(l*(n:ℝ)) = (n:ℝ)*(-l) by ring]

theorem gram_sum (a : ℝ) {l : ℝ} (hl : 0 < l) :
    HasSum (gram a l) (scale a l) := by
  have h := pure_sum (a * Real.exp (-l)) hl
  have hp := Real.one_lt_exp_iff.mpr hl
  have hx : 0 < 1 - (Real.exp l)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hd : a * Real.exp (-l) * (1-Real.exp (-l))⁻¹ = scale a l := by
    rw [Real.exp_neg,scale]
    have hz : 0 < Real.exp l - 1 := by linarith
    field_simp
  rw [hd] at h
  apply h.congr_fun
  intro n
  rw [gram,pure,show -(l*((n:ℝ)+1)) = -l + -(l*n) by ring,Real.exp_add]
  ring

theorem height_le {a : ℝ} (ha : 0 ≤ a) (l k : ℝ) (j : ℕ) : heights a l k j ≤ pure a l j := by
  have h := height_box ha l k j
  have p := density_nn ha l k j
  have t : density a l k j ≤ pure a l j :=
    mul_le_of_le_one_right (mul_nonneg ha (Real.exp_pos _).le) (cut_mem _).2
  unfold samples at h
  linarith [h.2]

theorem heights_sum {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (k : ℝ) :
    Summable (heights a l k) :=
  Summable.of_nonneg_of_le (fun j => (height_box ha l k j).1)
    (height_le ha l k) (pure_sum a hl).summable

theorem heights_first {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (k : ℝ) :
    Summable (fun j : ℕ => (j:ℝ) * heights a l k j) := by
  have hl' : 0 < l/2 := by linarith
  apply Summable.of_nonneg_of_le
    (fun j => mul_nonneg (Nat.cast_nonneg _) (height_box ha l k j).1) _
    (pure_sum (2*a/l) hl').summable
  intro j
  apply le_trans (mul_le_mul_of_nonneg_left (height_le ha l k j) (Nat.cast_nonneg j))
  have hx := Real.add_one_le_exp ((l/2)*j)
  have hh : (j:ℝ) ≤ 2/l * Real.exp ((l/2)*j) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith
  apply le_trans (mul_le_mul_of_nonneg_right hh (show 0 ≤ pure a l j by unfold pure; positivity))
  unfold pure
  rw [show -(l/2*(j:ℝ)) = l/2*j + -(l*j) by ring,Real.exp_add]
  exact le_of_eq (by ring)

theorem bank_first (s : Finset ι) (a l : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (k : ℝ) :
    Summable (fun j : ℕ => (j:ℝ) * bank s a l k j) := by
  unfold bank
  simp_rw [Finset.mul_sum]
  exact summable_sum (fun i h => heights_first (ha i h) (hl i h) k)

def bankHats (s : Finset ι) (a l : ι → ℝ) (k : ℝ) (j : ℕ) :=
  ∑ i ∈ s, hats (a i) (l i) k j

theorem heights_zero {a k : ℝ} (ha : 0 ≤ a) (l : ℝ) (hk : 0 < k)
    {j : ℕ} (hj : (j:ℝ) ≤ 4*k) : heights a l k j = 0 := by
  have h := height_box ha l k j
  rw [samples,density_zero hk hj] at h
  linarith [h.1,h.2]

theorem bank_zero (s : Finset ι) (a l : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j ≤ 4*k) : bank s a l k j = 0 :=
  Finset.sum_eq_zero fun i hi => heights_zero (ha i hi) (l i)
    (show 0 < (k:ℝ) by exact_mod_cast hk) (by exact_mod_cast hj)

theorem hat_zero {k c : ℝ} (hk : 0 < k) (hc : c+1 ≤ 4*k) (a l : ℝ) :
    mass (density a l k) c = 0 := by
  calc
    _ = ∫ _ : ℝ in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have ht1 := ht.2
      dsimp only
      rw [density_zero hk (show c-1+t ≤ 4*k by linarith),
        density_zero hk (show c+t ≤ 4*k by linarith)]
      ring
    _ = 0 := by simp

theorem bankHats_zero (s : Finset ι) (a l : ι → ℝ)
    {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j < 4*k) :
    bankHats s a l k j = 0 := by
  have ht : j+1 ≤ 4*k := hj
  exact Finset.sum_eq_zero fun i _ => hat_zero
    (show 0 < (k:ℝ) by exact_mod_cast hk) (show (j:ℝ)+1 ≤ 4*(k:ℝ) by exact_mod_cast ht)
    (a i) (l i)

theorem weights_sum (s : Finset ι) (a l : ι → ℝ) (k : ℝ) (j : ℕ) :
    Moments.weights (bankHats s a l k) (bank s a l k) j =
    ∑ i ∈ s, Cap.tap (samples (a i) (l i) k) (hats (a i) (l i) k) j := by
  unfold Moments.weights bankHats bank heights Cap.tap
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]

theorem bank_taps (s : Finset ι) (a l : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    0 ≤ Moments.weights (bankHats s a l k) (bank s a l k) j := by
  rw [weights_sum]
  apply Finset.sum_nonneg
  intro i hi
  have hkp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have z : samples (a i) (l i) k 1 = 0 := by
    unfold samples
    rw [Nat.cast_one,density_zero hkp (by linarith : 1 ≤ 4*(k:ℝ))]
  exact Moments.capped_weights (p := samples (a i) (l i) k)
    (fun _ => density_nn (ha i hi) _ _ _) (hats_nn (ha i hi) _ _) z j

theorem fast_time {α l k : ℝ} (hα : 0 < α) (hl : α ≤ l) (hk : 0 < k) :
    Real.exp (-(l*(4*k))) ≤ (24/α^4)/k^4 := by
  have h := Real.pow_div_factorial_le_exp (α*k) (mul_pos hα hk).le 4
  norm_num [Nat.factorial] at h
  have h' : Real.exp (α*k) ≤ Real.exp (l*(4*k)) := by
    rw [Real.exp_le_exp]
    have hm := mul_le_mul_of_nonneg_right (show α ≤ l*4 by linarith) hk.le
    linarith
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  field_simp
  rw [show k*l*4 = l*(4*k) by ring]
  linarith

theorem translated {a l k : ℝ} {n j : ℕ} (hj : (j:ℝ) = (n:ℝ)+1+4*k) :
    samples a l k j =
      Real.exp (-(l*(4*k))) * cut (((j:ℝ)-4*k)/k) * gram a l n := by
  rw [samples,density,gram,hj,
    show -(l*((n:ℝ)+1+4*k)) = -(l*(4*k)) + -(l*((n:ℝ)+1)) by ring, Real.exp_add]
  ring

theorem small_time {l k j : ℝ} (hl : 0 ≤ l) (hk : 0 < k)
    (hj : 4*k ≤ j) (he : j ≤ 4*k+2) :
    Real.exp (-(l*(4*k))) * cut ((j-4*k)/k) ≤ 35*2^4/k^4 := by
  have ht : Real.exp (-(l*(4*k))) ≤ 1 := by
    rw [← Real.exp_zero,Real.exp_le_exp]
    exact neg_nonpos.mpr (by positivity)
  apply le_trans (mul_le_of_le_one_left (cut_mem _).1 ht)
  apply le_trans (cut_fourth (div_nonneg (sub_nonneg.mpr hj) hk.le))
  rw [div_pow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith) 4) (by norm_num)

theorem residual_zero {a k : ℝ} (ha : 0 ≤ a) (l α : ℝ) (hk : 0 < k)
    {j : ℕ} (hj : (j:ℝ) ≤ 4*k) : residual α a l k j = 0 := by
  rw [residual,heights_zero ha l hk hj,ideal,
      before (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj) hk.le)]
  ring

theorem residual_shift {a l k α : ℝ} (ha : 0 ≤ a) (hl : 0 < l) (hk : 0 < k)
    (hα : 0 < α) (hu : α ≤ 1/4) {j n : ℕ}
    (hj : (j:ℝ) = (n:ℝ)+1+4*k) :
    |residual α a l k j| ≤ constant α / k^4 * gram a l n := by
  have q := height_box ha l k j
  have gg : 0 ≤ gram a l n := mul_nonneg ha (Real.exp_pos _).le
  have hc : 0 ≤ constant α := by unfold constant; positivity
  by_cases hs : l ≤ α
  · have hi : ideal α a l k j = 3/32 * samples a l k j := by
      rw [ideal,slow,if_pos hs,samples,density]
      ring
    rw [residual,hi]
    by_cases hcut : 4*k+3 ≤ (j:ℝ)
    · rw [sharp_cap ha hl.le (hs.trans hu) hk hcut,sub_self,abs_zero]
      exact mul_nonneg (div_nonneg hc (by positivity)) gg
    · have h2 : (j:ℝ) ≤ 4*k+2 := by
        have nn : n ≤ 1 := by
          by_contra! hh
          have hn : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
          linarith
        have hn : (n:ℝ) ≤ 1 := by exact_mod_cast nn
        linarith
      rw [abs_of_nonpos (sub_nonpos.mpr q.2)]
      apply le_trans (show -(heights a l k j - 3/32 * samples a l k j) ≤
        3/32 * samples a l k j by linarith [q.1])
      rw [translated hj,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ gg
      have ht := small_time hl.le hk
        (show 4*k ≤ (j:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) n]) h2
      apply le_trans (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 3/32 by norm_num))
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold constant
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
  · rw [residual,ideal,slow,if_neg hs,mul_zero,sub_zero,abs_of_nonneg q.1]
    apply le_trans q.2
    rw [translated hj,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ gg
    have ht := le_trans (mul_le_of_le_one_right (Real.exp_pos (-(l*(4*k)))).le
      (cut_mem (((j:ℝ)-4*k)/k)).2) (fast_time hα (le_of_not_ge hs) hk)
    apply le_trans (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ 3/32 by norm_num))
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold constant
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)

theorem residual_sum {a l α : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hα : 0 < α) (hu : α ≤ 1/4) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun j => |residual α a l k j|) ∧
    (∑' j, |residual α a l k j|) ≤ constant α / (k:ℝ)^4 * scale a l := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  let f := fun j => |residual α a l k j|
  let N := 4*k+1
  have z : (∑ j ∈ Finset.range N, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h : j ≤ 4*k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    exact (congrArg abs (residual_zero ha l α hk' (show (j:ℝ) ≤ 4*k by exact_mod_cast h))).trans abs_zero
  have h (n : ℕ) : f (n+N) ≤ constant α / (k:ℝ)^4 * gram a l n := by
    apply residual_shift ha hl hk' hα hu
    unfold N
    push_cast
    ring
  have g := (gram_sum a hl).mul_left (constant α / (k:ℝ)^4)
  have s : Summable (fun n => f (n+N)) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h g.summable
  have hs : Summable f := (summable_nat_add_iff N).mp s
  have e := (hasSum_nat_add_iff' N).mpr hs.hasSum
  rw [z,sub_zero] at e
  have he := s.tsum_le_tsum h g.summable
  rw [e.tsum_eq,g.tsum_eq] at he
  exact ⟨hs,he⟩

theorem bank_error_eq (s : Finset ι) (a l : ι → ℝ) (α k : ℝ) (j : ℕ) :
    bankError s a l α k j = ∑ i ∈ s, residual α (a i) (l i) k j := by
  unfold bankError bank slowBank residual ideal
  rw [Finset.mul_sum, Finset.sum_sub_distrib]

theorem bank_bound (s : Finset ι) (a l : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    {α : ℝ} (hα : 0 < α) (hu : α ≤ 1/4) {k : ℕ} (hk : 1 ≤ k) :
    Summable (bank s a l k) ∧
    Summable (fun j => |bankError s a l α k j|) ∧
    (∑' j, |bankError s a l α k j|) ≤ constant α * (∑ i ∈ s, scale (a i) (l i)) / (k:ℝ)^4 := by
  refine ⟨summable_sum (fun i hi => heights_sum (ha i hi) (hl i hi) k), ?_⟩
  let f := fun i j => |residual α (a i) (l i) k j|
  have hs : ∀ i ∈ s, Summable (f i) :=
    fun i hi => (residual_sum (ha i hi) (hl i hi) hα hu hk).1
  have e (j : ℕ) : |bankError s a l α k j| ≤ ∑ i ∈ s, f i j := by
    rw [bank_error_eq]
    exact Finset.abs_sum_le_sum_abs _ _
  have h := summable_sum hs
  have he : Summable (fun j => |bankError s a l α k j|) :=
    Summable.of_nonneg_of_le (fun j => abs_nonneg _) e h
  refine ⟨he,(he.tsum_le_tsum e h).trans ?_⟩
  rw [Summable.tsum_finsetSum hs,mul_div_right_comm,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => (residual_sum (ha i hi) (hl i hi) hα hu hk).2)

#print axioms septic
#print axioms shape_mono
#print axioms level_mem
#print axioms level_mono
#print axioms cut_mono
#print axioms before
#print axioms after
#print axioms cut_mem
#print axioms factor_mono
#print axioms cut_fourth
#print axioms four_fifths
#print axioms density_nn
#print axioms density_zero
#print axioms density_half
#print axioms density_cont
#print axioms mass_floor
#print axioms hats_nn
#print axioms height_box
#print axioms slow_cap
#print axioms cut_lower
#print axioms fourth_tangent
#print axioms left_point
#print axioms left_hat
#print axioms right_hat
#print axioms sharp_cap
#print axioms density_geometric
#print axioms mass_geometric
#print axioms tail_geometric
#print axioms pure_sum
#print axioms gram_sum
#print axioms height_le
#print axioms heights_sum
#print axioms heights_first
#print axioms bank_first
#print axioms heights_zero
#print axioms bank_zero
#print axioms hat_zero
#print axioms bankHats_zero
#print axioms weights_sum
#print axioms bank_taps
#print axioms fast_time
#print axioms translated
#print axioms small_time
#print axioms residual_zero
#print axioms residual_shift
#print axioms residual_sum
#print axioms bank_error_eq
#print axioms bank_bound
end
end Periodic.Taper
