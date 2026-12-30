import PhaseCell
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace Periodic.FifthOrbit
noncomputable section
open Filter Topology Finset
set_option maxHeartbeats 1200000

/-- Critical heights in Theorem 23, using the positive root. -/
def h : ℕ → ℝ
  | 0 => 1/2
  | i+1 => (Real.sqrt (1 + 4*h i - 4*(h i)^2) - 1) / 2

def delta (i : ℕ) : ℝ := h i - h (i+1)
def charge (i : ℕ) : ℝ := 2*delta i / (1-delta i)

def s : ℕ → ℝ
  | 0 => 0
  | i+1 => ((1-2*h i)*s i+1)/(1+2*h (i+1))

def y (i : ℕ) : ℝ := 1/(6*h i) - s i

def term (i : ℕ) : ℝ :=
  ((1-delta i)⁻¹^2-1)*(2/(3*(1-delta i))-(s (i+1)-s i))

theorem orbit (i : ℕ) :
    0 < h i ∧ h i ≤ 1/2 ∧ delta i = (h i)^2 + (h (i+1))^2 := by
  have step (n : ℕ) (a : 0 < h n) (b : h n ≤ 1/2) :
      0 < h (n+1) ∧ delta n = (h n)^2 + (h (n+1))^2 := by
    have e : 1 < 1 + 4*h n - 4*(h n)^2 := by
      nlinarith [mul_pos a (show 0 < 1-h n by linarith)]
    have sq := Real.sq_sqrt (show 0 ≤ 1 + 4*h n - 4*(h n)^2 by linarith)
    have nn := Real.sqrt_nonneg (1 + 4*h n - 4*(h n)^2)
    unfold delta
    rw [h]
    constructor <;> nlinarith
  have pair : 0 < h i ∧ h i ≤ 1/2 := by
    induction i with
    | zero => norm_num [h]
    | succ i ih =>
      obtain ⟨a,b⟩ := step i ih.1 ih.2
      unfold delta at b
      exact ⟨a, by nlinarith [ih.2]⟩
  exact ⟨pair.1, pair.2, (step i pair.1 pair.2).2⟩

theorem increments (i : ℕ) : 0 < delta i ∧ delta i < 1/3 := by
  obtain ⟨a,b,e⟩ := orbit i
  have c := (orbit (i+1)).1
  have r : h (i+1) = h i - delta i := by unfold delta; ring
  constructor
  · nlinarith [sq_pos_of_pos a]
  · by_contra! t
    have u : delta i < 1/2 := by linarith
    have v : (h (i+1))^2 ≤ (1/2 - delta i)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr b)
        (show 0 ≤ 1/2-delta i+h (i+1) by linarith)]
    have w := mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ 5/3 - delta i by linarith)
    nlinarith

theorem decreasing : Antitone h := by
  apply antitone_nat_of_succ_le
  intro i
  exact le_of_sub_nonneg (increments i).1.le

theorem reciprocal (i : ℕ) :
    1/h (i+1) - 1/h i = 2 + charge i := by
  obtain ⟨a,_,e⟩ := orbit i
  have b := (orbit (i+1)).1
  have f : 0 < 1-delta i := by linarith [(increments i).2]
  rw [Periodic.PhaseCell.reciprocal a b e]
  change 2 + (delta i)^2/(h i*h (i+1)) = 2 + 2*delta i/(1-delta i)
  congr 1
  have r : delta i*(1-delta i) = 2*(h i*h (i+1)) := by
    unfold delta at e ⊢
    nlinarith
  field_simp
  linear_combination delta i * r

theorem charge_le (i : ℕ) : 0 ≤ charge i ∧ charge i ≤ 3*delta i := by
  obtain ⟨p,q⟩ := increments i
  have f : 0 < 1-delta i := by linarith
  unfold charge
  refine ⟨by positivity, (div_le_iff₀ f).mpr ?_⟩
  nlinarith

theorem sensitivity (i : ℕ) :
    (1+2*h (i+1))*s (i+1)=(1-2*h i)*s i+1 := by
  have b := (orbit (i+1)).1
  rw [s]
  field_simp

theorem barrier_step (i : ℕ) :
    (1+2*h (i+1))*y (i+1) = (1-2*h i)*y i + charge i/6 := by
  have a := (orbit i).1
  have b := (orbit (i+1)).1
  have e (u : ℝ) (hu : 0 < u) (v : ℝ) :
      (1+v*u)*(1/(6*u)) = (1/u+v)/6 := by field_simp
  unfold y
  rw [mul_sub, mul_sub (1-2*h i), e _ b, sub_eq_add_neg (1:ℝ) (2*h i),
      ← neg_mul, e _ a]
  linarith [sensitivity i,reciprocal i]

theorem barrier (i : ℕ) : 0 ≤ y i ∧ y i ≤ h i := by
  induction i with
  | zero => norm_num [y,h,s]
  | succ i ih =>
    have b := (orbit (i+1)).1
    obtain ⟨_,a,e⟩ := orbit i
    obtain ⟨u,v⟩ := charge_le i
    apply Periodic.PhaseCell.envelope ih.1 ih.2 a b.le e _ _ (barrier_step i)
    · linarith
    · change charge i/6 ≤ delta i
      linarith [(increments i).1]

theorem difference (i : ℕ) :
    s (i+1)-s i = 1/3+2*(h i*y i + h (i+1)*y (i+1)) := by
  have a := (orbit i).1
  have b := (orbit (i+1)).1
  have r (j : ℕ) (u : 0 < h j) : h j*y j = 1/6-h j*s j := by
    unfold y
    field_simp
  rw [r _ a, r _ b]
  linarith [sensitivity i]

theorem estimate (i : ℕ) :
    1/3 ≤ s (i+1)-s i ∧ s (i+1)-s i ≤ 1/3+2*delta i := by
  rw [difference, (orbit i).2.2]
  have a := (orbit i).1
  have b := (orbit (i+1)).1
  obtain ⟨p,q⟩ := barrier i
  obtain ⟨r,t⟩ := barrier (i+1)
  constructor
  · nlinarith [mul_nonneg a.le p,mul_nonneg b.le r]
  · nlinarith [mul_le_mul_of_nonneg_left q a.le, mul_le_mul_of_nonneg_left t b.le]

theorem positive (i : ℕ) : 0 < term i :=
  Periodic.PhaseCell.strictBracket (increments i).1 (increments i).2 (estimate i).2

theorem vanishes : Tendsto h atTop (𝓝 0) := by
  have b : BddBelow (Set.range h) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (orbit i).1.le
  have L := tendsto_atTop_ciInf decreasing b
  have R := L.comp (tendsto_add_atTop_nat 1)
  have A := L.sub R
  have B := (L.pow 2).add (R.pow 2)
  have C : (fun i => h i - h (i+1)) = (fun i => (h i)^2 + (h (i+1))^2) :=
    funext fun i => (orbit i).2.2
  change Tendsto (fun i => h i - h (i+1)) _ _ at A
  rw [C] at A
  have E := tendsto_nhds_unique A B
  have H : (⨅ i, h i) = 0 := by nlinarith
  rwa [H] at L

theorem sum_delta : HasSum delta (1/2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => (increments i).1.le)]
  have u : (fun n => ∑ i ∈ range n, delta i) = fun n => h 0-h n :=
    funext fun n => sum_range_sub' h n
  rw [u]
  simpa only [h, sub_zero] using (tendsto_const_nhds (x:= h 0)).sub vanishes

theorem tail_delta (m : ℕ) : HasSum (fun i => delta (i+m)) (h m) := by
  rw [hasSum_nat_add_iff]
  change HasSum delta (h m + ∑ i ∈ range m, (h i - h (i+1)))
  rw [sum_range_sub', add_sub_cancel, h]
  exact sum_delta

theorem shift_summable : Summable charge :=
  Summable.of_nonneg_of_le (fun i => (charge_le i).1) (fun i => (charge_le i).2)
    (sum_delta.summable.mul_left 3)

#print axioms orbit
#print axioms increments
#print axioms decreasing
#print axioms reciprocal
#print axioms charge_le
#print axioms sensitivity
#print axioms barrier_step
#print axioms barrier
#print axioms difference
#print axioms estimate
#print axioms positive
#print axioms vanishes
#print axioms sum_delta
#print axioms tail_delta
#print axioms shift_summable
end
end Periodic.FifthOrbit
