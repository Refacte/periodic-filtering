import Abel132
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.Filter.AtTopBot.Basic
open Finset Filter Topology
namespace Filter132.Limit
open Filter132.Abel

theorem absolute_mix (p x : ℕ → ℝ) (M : ℝ) (hm : Monotone p)
    (hp : ∀ n, p n ≤ 1) (hx : ∀ n, |x n| ≤ M) :
    Summable (fun i => (p (i+1)-p i) * x (i+1)) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hx 0)
  apply Summable.of_norm
  apply summable_of_sum_range_le (c := (1-p 0)*M) (fun n => norm_nonneg _)
  intro n
  calc
    _ ≤ ∑ i ∈ range n, (p (i+1)-p i)*M := by
      apply sum_le_sum
      intro i _
      have hd := sub_nonneg.mpr (hm (Nat.le_succ i))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (hx _) hd
    _ = (p n-p 0)*M := by rw [← sum_mul, mass]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_right (hp _) _) hM

theorem representation (p x : ℕ → ℝ) (M : ℝ) (hm : Monotone p)
    (hp : Tendsto p atTop (𝓝 1)) (hx : ∀ n, |x n| ≤ M)
    (hx0 : Tendsto x atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ range n, p i*(x i-x (i+1))) atTop
      (𝓝 (p 0*x 0 + ∑' i, (p (i+1)-p i)*x (i+1))) := by
  have hu : ∀ i, p i ≤ 1 := fun i =>
    ge_of_tendsto hp ((eventually_ge_atTop i).mono fun _ hi => hm hi)
  have hs := (absolute_mix p x M hm hu hx).hasSum.tendsto_sum_nat
  have he := ((tendsto_const_nhds (x:=p 0*x 0)).add hs).sub (hp.mul hx0)
  rw [mul_zero, sub_zero] at he
  apply he.congr'
  apply Eventually.of_forall
  intro n
  exact (sub_eq_iff_eq_add.mpr (telescope x p n).symm)

theorem signed_max (p x : ℕ → ℝ) (V M : ℝ) (hm : Monotone p)
    (hp : Tendsto p atTop (𝓝 1)) (hx : ∀ n, x (n+1) ≤ M)
    (hx0 : Tendsto x atTop (𝓝 0))
    (hv : Tendsto (fun n => ∑ i ∈ range n, p i*(x i-x (i+1))) atTop (𝓝 V)) :
    V ≤ p 0*x 0 + (1-p 0)*M := by
  have h := le_of_tendsto_of_tendsto (hv.add (hp.mul hx0))
    ((tendsto_const_nhds (x:=p 0*x 0)).add ((hp.sub (tendsto_const_nhds (x:=p 0))).mul
      (tendsto_const_nhds (x:=M))))
    (Eventually.of_forall fun n => signed_tail x p n M (fun i _ => hm (Nat.le_succ i))
      (fun i _ => hx i))
  simpa using h

theorem norm_bound (p x : ℕ → ℝ) (V M : ℝ) (hm : Monotone p)
    (hp : Tendsto p atTop (𝓝 1)) (h0 : 0 ≤ p 0)
    (hx : ∀ n, |x n| ≤ M) (hx0 : Tendsto x atTop (𝓝 0))
    (hv : Tendsto (fun n => ∑ i ∈ range n, p i*(x i-x (i+1))) atTop (𝓝 V)) :
    |V| ≤ M := by
  have hi := signed_max p x V M hm hp (fun n => (abs_le.mp (hx _)).2) hx0 hv
  have hneg : Tendsto (fun n => ∑ i ∈ range n, p i*((-x) i-(-x) (i+1))) atTop (𝓝 (-V)) := by
    apply hv.neg.congr'
    apply Eventually.of_forall
    intro n
    simp only [Pi.neg_apply, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hn : Tendsto (-x) atTop (𝓝 0) := by simpa using hx0.neg
  have lo := signed_max p (-x) (-V) M hm hp
    (fun n => by simpa using (neg_le_abs (x (n+1))).trans (hx (n+1))) hn hneg
  simp only [Pi.neg_apply] at lo
  rcases abs_le.mp (hx 0) with ⟨a,b⟩
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left a h0]
  · linarith [mul_le_mul_of_nonneg_left b h0]

#print axioms absolute_mix
#print axioms representation
#print axioms signed_max
#print axioms norm_bound
-- The response to tails of one impulse tends exactly to p k.
noncomputable def impulse (k n : ℕ) : ℝ := if n ≤ k then 1 else 0

theorem input_zero (k : ℕ) : Tendsto (impulse k) atTop (𝓝 0) := by
  apply (tendsto_const_nhds (x:=(0:ℝ))).congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  simp [impulse, not_le.mpr hn]

theorem impulse_response (p : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun n => ∑ i ∈ range n, p i*(impulse k i-impulse k (i+1))) atTop (𝓝 (p k)) := by
  apply (tendsto_const_nhds (x:=p k)).congr'
  filter_upwards [eventually_gt_atTop k] with n hn
  rw [sum_eq_single_of_mem k (mem_range.mpr hn)]
  · simp [impulse]
  intro i _ hi
  rcases lt_or_gt_of_ne hi with h|h
  · simp [impulse,h.le,h]
  · simp [impulse,not_le.mpr h,not_le.mpr (Nat.lt_succ_of_lt h)]

theorem optimal (p : ℕ → ℝ) (hp : Tendsto p atTop (𝓝 1)) (C : ℝ)
    (hc : ∀ (x : ℕ → ℝ) (v : ℝ), (∀ n, |x n| ≤ 1) → Tendsto x atTop (𝓝 0) →
      Tendsto (fun n => ∑ i ∈ range n, p i*(x i-x (i+1))) atTop (𝓝 v) → |v| ≤ C) :
    1 ≤ C := by
  apply sharp hp
  intro k
  apply (le_abs_self _).trans
  apply hc (impulse k) _ _ (input_zero k) (impulse_response p k)
  intro n
  unfold impulse
  split <;> simp

-- Telescoping site errors. The terminal limit is recorded, even if nonzero.
theorem site_finite (p x h : ℕ → ℝ)
    (hs : ∀ n, p n*(x n-x (n+1)) = h n-h (n+1)) (n : ℕ) :
    (∑ i ∈ range n, p i*(x i-x (i+1))) = h 0-h n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, hs]; ring

theorem site_identity (p x h : ℕ → ℝ) (M b : ℝ) (hm : Monotone p)
    (hp : Tendsto p atTop (𝓝 1)) (hx : ∀ n, |x n| ≤ M)
    (hx0 : Tendsto x atTop (𝓝 0)) (hb : Tendsto h atTop (𝓝 b))
    (hs : ∀ n, p n*(x n-x (n+1)) = h n-h (n+1)) :
    h 0-b = p 0*x 0 + ∑' i, (p (i+1)-p i)*x (i+1) := by
  apply tendsto_nhds_unique _ (representation p x M hm hp hx hx0)
  apply ((tendsto_const_nhds (x:=h 0)).sub hb).congr'
  exact Eventually.of_forall fun n => (site_finite p x h hs n).symm

#print axioms input_zero
#print axioms impulse_response
#print axioms optimal
#print axioms site_finite
#print axioms site_identity

end Filter132.Limit
