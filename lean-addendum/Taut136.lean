import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FunProp

open Finset Filter Topology
namespace Filter136.Taut
noncomputable section
set_option maxHeartbeats 1600000

def intervals (E S : ℕ → ℝ) (B : ℝ) (n : ℕ) : Prop :=
  ∀ i j, i ≤ j → j ≤ n → E j - E i ≤ B + S j - S i

def carry (E S : ℕ → ℝ) : ℕ → ℝ
  | 0 => S 0 - E 0
  | i+1 => max (carry E S i) (S (i+1)-E (i+1))

def fill (E S : ℕ → ℝ) (i : ℕ) := E i + carry E S i
def inc (E : ℕ → ℝ) (i : ℕ) := E (i+1) - E i

theorem low (E S : ℕ → ℝ) (i : ℕ) : S i ≤ fill E S i := by
  unfold fill
  cases i with
  | zero => rw [carry]; linarith
  | succ j => rw [carry]; linarith [le_max_right (carry E S j) (S (j+1)-E (j+1))]

theorem high {E S : ℕ → ℝ} {B : ℝ} {n : ℕ}
    (h : intervals E S B n) {i : ℕ} (hi : i ≤ n) : fill E S i ≤ S i+B := by
  have a : ∀ j ≤ i, carry E S j ≤ S i+B - E i := by
    intro j
    induction j with
    | zero => intro hj; rw [carry]; linarith [h 0 i hj hi]
    | succ j ih =>
      intro hj
      rw [carry]
      exact max_le (ih (by omega)) (by linarith [h (j+1) i hj hi])
  unfold fill
  linarith [a i le_rfl]

theorem gain (E S : ℕ → ℝ) (i : ℕ) : inc E i ≤ inc (fill E S) i := by
  unfold inc fill
  rw [carry]
  linarith [le_max_left (carry E S i) (S (i+1)-E (i+1))]

theorem in_wall {Y S : ℕ → ℝ} {B : ℝ} {n : ℕ}
    (lo : ∀ i ≤ n, S i ≤ Y i) (hi : ∀ i ≤ n, Y i ≤ S i+B) : intervals Y S B n := by
  intro i j hij hj
  linarith [lo i (hij.trans hj), hi j hj]

def price (ε v : ℝ) := 1/(2 * Real.sqrt (v+ε))
def val (T E : ℕ → ℝ) (n : ℕ) (ε : ℝ) :=
  ∑ i ∈ range n, T i * Real.sqrt (inc E i / T i + ε)

theorem price_down {ε a b : ℝ} (he : 0 < ε) (ha : 0 ≤ a) (hb : a ≤ b) :
    price ε b ≤ price ε a := by
  unfold price
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num)

theorem tangent {t ε x y : ℝ} (ht : 0 < t) (he : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    t*Real.sqrt (x/t+ε) - t*Real.sqrt (y/t+ε) ≤ price ε (y/t)*(x-y) := by
  have X : 0 ≤ x/t + ε := by positivity
  have Y : 0 < y/t + ε := by positivity
  have g := mul_nonneg ht.le (sq_nonneg (Real.sqrt (x/t+ε)-Real.sqrt (y/t+ε)))
  have k : 0 < Real.sqrt (y/t+ε) := by positivity
  have l : t*(Real.sqrt (x/t+ε))^2 = x+t*ε := by
    rw [Real.sq_sqrt X]; field_simp
  have m : t*(Real.sqrt (y/t+ε))^2 = y+t*ε := by
    rw [Real.sq_sqrt Y.le]; field_simp
  unfold price
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [g,l,m]

theorem parts (a D : ℕ → ℝ) (h0 : D 0 = 0) (n : ℕ)
    (hc : ∀ i < n, (a i - a (i+1))*D (i+1) ≤ 0) :
    ∑ i ∈ range (n+1), a i*(D (i+1)-D i) ≤ a n * D (n+1) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    have hl := ih (fun i hi => hc i (by omega))
    rw [sum_range_succ]
    linarith only [hl, hc n (by omega)]

def contact (T S Y : ℕ → ℝ) (B : ℝ) (n : ℕ) : Prop :=
  ∀ i, i+1 < n →
    (inc Y i/T i < inc Y (i+1)/T (i+1) → Y (i+1) = S (i+1)+B) ∧
    (inc Y (i+1)/T (i+1) < inc Y i/T i → Y (i+1) = S (i+1))

theorem smooth {T E Y S : ℕ → ℝ} {B ε : ℝ} {n : ℕ}
    (he : 0 < ε) (ht : ∀ i < n, 0 < T i) (hc : contact T S Y B n)
    (hx : ∀ i < n, 0 ≤ inc E i) (hy : ∀ i < n, 0 ≤ inc Y i)
    (hu : ∀ i ≤ n, E i ≤ S i + B) (hl : ∀ i ≤ n, S i ≤ E i)
    (h0 : E 0 = Y 0) (hn : E n ≤ Y n) : val T E n ε ≤ val T Y n ε := by
  cases n with
  | zero => simp [val]
  | succ n =>
    let a := fun i => price ε (inc Y i / T i)
    let D := fun i => E i - Y i
    have d0 : D 0 = 0 := by simp [D,h0]
    have sign : ∀ i < n, (a i - a (i+1))*D (i+1) ≤ 0 := by
      intro i hi
      obtain ⟨u,l⟩ := hc i (by omega)
      have h1 := div_nonneg (hy i (by omega)) (ht i (by omega)).le
      have h2 := div_nonneg (hy (i+1) (by omega)) (ht (i+1) (by omega)).le
      unfold a D
      rcases lt_trichotomy (inc Y i / T i) (inc Y (i+1)/T (i+1)) with h|h|h
      · rw [u h]
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (price_down he h1 h.le))
          (sub_nonpos.mpr (hu _ (by omega)))
      · rw [h]; simp
      · rw [l h]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (price_down he h2 h.le))
          (sub_nonneg.mpr (hl _ (by omega)))
    have an : 0 ≤ a n := by unfold a price; positivity
    unfold val
    rw [← sub_nonpos, ← sum_sub_distrib]
    refine le_trans ?_ ((parts a D d0 n sign).trans
      (mul_nonpos_of_nonneg_of_nonpos an (sub_nonpos.mpr hn)))
    apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    rw [show D (i+1)-D i=inc E i-inc Y i by unfold D inc; ring]
    exact tangent (ht i h) he (hx i h) (hy i h)

theorem optimal {T E Y S : ℕ → ℝ} {B : ℝ} {n : ℕ}
    (ht : ∀ i < n, 0 < T i) (hc : contact T S Y B n)
    (hx : ∀ i < n, 0 ≤ inc E i) (hy : ∀ i < n, 0 ≤ inc Y i)
    (hw : intervals E S B n) (h0 : Y 0 = S 0) (hn : Y n = S n+B) :
    val T E n 0 ≤ val T Y n 0 := by
  have sm (ε : ℝ) (he : 0 < ε) : val T (fill E S) n ε ≤ val T Y n ε :=
    smooth he ht hc (fun i hi => (hx i hi).trans (gain E S i)) hy
      (fun _ hi => high hw hi) (fun i _ => low E S i)
      (by simp [fill,carry,h0]) ((high hw le_rfl).trans hn.ge)
  have ct (A : ℕ → ℝ) : Continuous (val T A n) := by unfold val; fun_prop
  have lim (A : ℕ → ℝ) : Tendsto (val T A n) (𝓝[>] 0) (𝓝 (val T A n 0)) :=
    (ct A).continuousAt.continuousWithinAt
  apply le_trans _ (le_of_tendsto_of_tendsto (lim (fill E S)) (lim Y)
    (eventually_mem_nhdsWithin.mono fun ε hε => sm ε hε))
  unfold val
  apply sum_le_sum
  intro i hi
  have t := (ht i (mem_range.mp hi)).le
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (add_le_add_left (div_le_div_of_nonneg_right (gain E S i) t) _)) t

#print axioms low
#print axioms high
#print axioms gain
#print axioms in_wall
#print axioms price_down
#print axioms tangent
#print axioms parts
#print axioms smooth
#print axioms optimal
end
end Filter136.Taut
