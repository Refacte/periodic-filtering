import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite obstructions for fixed-degree recurrence tails. -/
noncomputable section
namespace Periodic.Sharpness
set_option maxHeartbeats 1200000
open Finset

/-- Eliminate one row and column by a divided difference. -/
theorem cauchy {ι : Type} [DecidableEq ι] (X Y : ι → ℝ)
    (xp : ∀ i, 0 < X i) (yp : ∀ i, 0 < Y i)
    (xi : Function.Injective X) (yi : Function.Injective Y)
    (s : Finset ι) (c : ι → ℝ)
    (eq : ∀ i ∈ s, ∑ j ∈ s, c j / (X i + Y j) = 0) :
    ∀ j ∈ s, c j = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a s ha ih =>
    let d := fun j => c j * (Y j - Y a) / (X a + Y j)
    have heq (i : ι) (hi : i ∈ s) : ∑ j ∈ s, d j / (X i + Y j) = 0 := by
      have ne : X i - X a ≠ 0 := sub_ne_zero.mpr (fun h => ha ((xi h) ▸ hi))
      have vanish : d a = 0 := by simp [d]
      apply (mul_eq_zero.mp ?_).resolve_left ne
      calc
        _ = (X i - X a) * ∑ j ∈ insert a s, d j / (X i + Y j) := by
          rw [sum_insert ha, vanish, zero_div, zero_add]
        _ = (X i + Y a) * (∑ j ∈ insert a s, c j / (X i + Y j)) -
            (X a + Y a) * (∑ j ∈ insert a s, c j / (X a + Y j)) := by
          rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
          apply sum_congr rfl
          intro j _
          dsimp [d]
          have h1 := add_pos (xp i) (yp j)
          have h2 := add_pos (xp a) (yp j)
          field_simp
          ring
        _ = 0 := by rw [eq i (mem_insert_of_mem hi), eq a (mem_insert_self _ _), mul_zero, mul_zero, sub_zero]
    have zero (j : ι) (hj : j ∈ s) : c j = 0 := by
      have v := ih d heq j hj
      have h2 := add_pos (xp a) (yp j)
      have ne : Y j - Y a ≠ 0 := sub_ne_zero.mpr (fun h => ha ((yi h) ▸ hj))
      exact (mul_eq_zero.mp ((div_eq_zero_iff.mp v).resolve_right h2.ne')).resolve_right ne
    intro j hj
    rcases mem_insert.mp hj with rfl|h
    · have e := eq j (mem_insert_self _ _)
      rw [sum_insert ha, sum_eq_zero (fun i hi => by rw [zero i hi, zero_div]), add_zero] at e
      exact (div_eq_zero_iff.mp e).resolve_right (add_pos (xp j) (yp j)).ne'
    · exact zero j h

def remain (x r : ℝ) (k : ℕ) : ℝ := -(x*r^k)^3 / ((1536:ℝ) * (1/2+x*r^k))

theorem noKernel {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (h1 : r < 1)
    (d : ℕ) (c : ℕ → ℝ)
    (eq : ∀ i ≤ d, ∑ l ∈ range (d+1), c l * remain x r (i+l) = 0) :
    ∀ j ≤ d, c j = 0 := by
  let X := fun i : ℕ => 1 / (2*x*r^i)
  let Y := fun i : ℕ => r^i
  let b := fun j => c j * (Y j)^3
  have xp (i : ℕ) : 0 < X i := by unfold X; positivity
  have yp (i : ℕ) : 0 < Y i := pow_pos hr i
  have yi : Function.Injective Y := (pow_right_strictAnti₀ hr h1).injective
  have xi : Function.Injective X := by
    intro i j h
    simp only [X, one_div, inv_inj] at h
    exact yi (mul_left_cancel₀ (by positivity : 2*x ≠ 0) h)
  have he (i : ℕ) (hi : i ∈ range (d+1)) : ∑ j ∈ range (d+1), b j / (X i + Y j) = 0 := by
    have nn : -(x*r^i)^2 / 1536 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (by positivity)) (by norm_num)
    apply mul_left_cancel₀ nn
    rw [mul_zero]
    calc
      _ = ∑ l ∈ range (d+1), c l * remain x r (i+l) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro l _
        simp only [remain, pow_add, b, X, Y]
        field_simp
      _ = 0 := eq i (Nat.le_of_lt_succ (mem_range.mp hi))
  intro j hj
  exact (mul_eq_zero.mp (cauchy X Y xp yp xi yi _ b he j
    (mem_range.mpr (by omega)))).resolve_right (pow_ne_zero 3 (yp j).ne')

/-- A shift annihilator on one residue. -/
def Annihilator (d : ℕ) (c a : ℕ → ℝ) : Prop :=
  ∀ i : ℕ, ∑ l ∈ range (d+1), c l * a (i+l) = 0

def raisePoly (d : ℕ) (c : ℕ → ℝ) (r : ℝ) (l : ℕ) : ℝ :=
  (if l = 0 then 0 else c (l-1)) - (if l ≤ d then r * c l else 0)

theorem raise_lead (d : ℕ) (c : ℕ → ℝ) (r : ℝ) :
    raisePoly d c r (d+1) = c d := by simp [raisePoly]

theorem raise_eval (d : ℕ) (c a : ℕ → ℝ) (r : ℝ) (i : ℕ) :
    ∑ l ∈ range (d+2), raisePoly d c r l * a (i+l) =
      (∑ l ∈ range (d+1), c l * a (i+1+l)) -
      r * ∑ l ∈ range (d+1), c l * a (i+l) := by
  simp only [raisePoly, sub_mul, sum_sub_distrib]
  congr 1
  · rw [sum_range_succ']
    simp [add_assoc, Nat.add_comm 1]
  · rw [sum_range_succ, mul_sum]
    simp only [Nat.not_succ_le_self, if_false, zero_mul, add_zero]
    apply sum_congr rfl
    intro k hk
    rw [if_pos (Nat.le_of_lt_succ (mem_range.mp hk)), mul_assoc]

theorem add_mode {d : ℕ} {c a : ℕ → ℝ} (h : Annihilator d c a) (M r : ℝ) :
    Annihilator (d+1) (raisePoly d c r) (fun i => a i + M * r ^ i) := by
  intro i
  rw [raise_eval d c (fun i => a i + M * r ^ i) r i]
  simp only [mul_add, sum_add_distrib, h i, h (i+1), zero_add, mul_sum]
  rw [sub_eq_zero]
  apply sum_congr rfl
  intro k _
  rw [show i+1+k = i+k+1 by omega, pow_succ]
  ring

theorem scale_mode {d : ℕ} {c a : ℕ → ℝ} (h : Annihilator d c a) (M : ℝ) :
    Annihilator d c (fun i => M * a i) := by
  intro i
  simp_rw [mul_left_comm _ M, ← mul_sum, h i, mul_zero]

theorem future {d : ℕ} {c : ℕ → ℝ} {A : ℕ → ℕ → ℝ}
    (ha : ∀ k, Annihilator d c (fun i => A i k))
    (hs : ∀ i, Summable (fun k : ℕ => (k:ℝ) * A i k)) :
    Annihilator d c (fun i => ∑' k : ℕ, (k:ℝ) * A i k) := by
  intro i
  let f : ℕ → ℕ → ℝ := fun l k => c l * ((k:ℝ) * A (i+l) k)
  have hsum (l : ℕ) (_ : l ∈ range (d+1)) : Summable (f l) := (hs (i+l)).mul_left (c l)
  calc
    _ = ∑ l ∈ range (d+1), ∑' k, f l k := by simp only [f, tsum_mul_left]
    _ = ∑' k, ∑ l ∈ range (d+1), f l k := (Summable.tsum_finsetSum hsum).symm
    _ = ∑' _ : ℕ, (0:ℝ) := by
      apply tsum_congr
      intro k
      simp only [f, mul_left_comm _ (k:ℝ), ← mul_sum, ha k i, mul_zero]
    _ = 0 := tsum_zero

abbrev Board (d : ℕ) := Fin (d+1) → Fin (d+1) → ℝ

def hankel (d : ℕ) (a : ℕ → ℝ) : Board d := fun i j => a (i.val + j.val)

theorem kernel_iff (d : ℕ) (a : ℕ → ℝ) :
    (Matrix.of (hankel d a)).det ≠ 0 ↔
      ∀ c : ℕ → ℝ, (∀ i ≤ d, ∑ l ∈ range (d+1), c l * a (i+l) = 0) →
        ∀ j ≤ d, c j = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro h c hz j hj
    by_contra hn
    apply h
    refine ⟨fun l => c l.val, fun eq => hn (congrFun eq ⟨j,by omega⟩), ?_⟩
    funext i
    change ∑ l : Fin (d+1), a (i.val+l.val) * c l.val = 0
    simpa only [← Fin.sum_univ_eq_sum_range, mul_comm] using hz i.val (by omega)
  · rintro h ⟨v,hv,hz⟩
    let c (l : ℕ) := if hl : l < d+1 then v ⟨l,hl⟩ else 0
    have eq (i : ℕ) (hi : i ≤ d) : ∑ l ∈ range (d+1), c l * a (i+l) = 0 := by
      have t := congrFun hz (⟨i,by omega⟩ : Fin (d+1))
      change ∑ l : Fin (d+1), a (i+l.val) * v l = 0 at t
      rw [← Fin.sum_univ_eq_sum_range (fun l => c l * a (i+l))]
      simpa only [c, dif_pos (Fin.isLt _), Fin.eta, mul_comm] using t
    apply hv
    funext i
    simpa only [c, dif_pos i.isLt, Fin.eta] using h c eq i.val (by omega)

theorem gap {d : ℕ} {S : Set ℝ} (hs : IsCompact S)
    (F : ℝ → ℕ → ℝ)
    (hc : ∀ i, ContinuousOn (fun x => F x i) S)
    (hk : ∀ x ∈ S, ∀ c : ℕ → ℝ, (∀ i ≤ d, ∑ l ∈ range (d+1), c l * F x (i+l) = 0) →
        ∀ j ≤ d, c j = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ a c : ℕ → ℝ, (∃ j ≤ d, c j ≠ 0) →
      Annihilator d c a → ∃ k ≤ 2*d, δ ≤ |a k - F x k| := by
  let U : Set (Board d) := {A | (Matrix.of A).det ≠ 0}
  let φ : ℝ → Board d := fun x => hankel d (F x)
  have hf : ContinuousOn φ S := by
    rw [continuousOn_pi]
    intro i
    rw [continuousOn_pi]
    exact fun j => hc (i.val+j.val)
  have hdet : Continuous (fun A : Board d => Matrix.det (Matrix.of A)) := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  have op : IsOpen U := isOpen_ne_fun hdet continuous_const
  have incl : φ '' S ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    exact (kernel_iff d (F x)).mpr (hk x hx)
  obtain ⟨δ,pos,H⟩ := (hs.image_of_continuousOn hf).exists_thickening_subset_open op incl
  refine ⟨δ,pos,?_⟩
  rintro x hx a c ⟨j,hj,ne⟩ rel
  by_contra! failure
  have close : dist (hankel d a) (φ x) < δ := by
    refine (dist_pi_lt_iff pos).mpr (fun i => (dist_pi_lt_iff pos).mpr (fun l => ?_))
    rw [Real.dist_eq]
    exact failure (i.val+l.val) (by omega)
  exact ne ((kernel_iff d a).mp (H (Metric.mem_thickening_iff.mpr
    ⟨φ x, ⟨x,hx,rfl⟩,close⟩)) c (fun i _ => rel i) j hj)

def Recurs (d : ℕ) (a : ℕ → ℝ) : Prop :=
  ∃ m ≤ d, ∃ c : ℕ → ℝ, c m ≠ 0 ∧ Annihilator m c a

theorem pad {d : ℕ} {a : ℕ → ℝ} (h : Recurs d a) :
    ∃ c : ℕ → ℝ, c d ≠ 0 ∧ Annihilator d c a := by
  obtain ⟨m,hm,c,hc,ha⟩ := h
  induction d, hm using Nat.le_induction with
  | base => exact ⟨c,hc,ha⟩
  | succ n _ ih =>
    obtain ⟨b, hb, hn⟩ := ih
    exact ⟨raisePoly n b 0, by rw [raise_lead]; exact hb, by simpa using add_mode hn 0 0⟩

/-- Finite antidiagonal argument adapted from Filter83.Degree83.antiKernel. -/
theorem anti {d : ℕ} {a : ℕ → ℝ} (last : a d ≠ 0)
    (silent : ∀ j, d < j → j ≤ 2*d → a j = 0) (c : ℕ → ℝ)
    (vanish : ∀ i ≤ d, ∑ l ∈ range (d+1), c l * a (i+l) = 0) :
    ∀ j ≤ d, c j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have H := vanish (d-j) (by omega)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))] at H
    · rw [Nat.sub_add_cancel hj] at H
      exact (mul_eq_zero.mp H).resolve_right last
    · intro k hk hkj
      have hl := Finset.mem_range.mp hk
      rcases lt_or_gt_of_ne hkj with hlt|hgt
      · rw [ih k hlt (by omega), zero_mul]
      · rw [silent _ (by omega) (by omega), mul_zero]

theorem periodic_gap {d : ℕ} {S : Set ℝ} (hs : IsCompact S)
    (F : ℝ → ℕ → ℝ) (hc : ∀ k, ContinuousOn (fun x => F x k) S)
    (last : ∀ x ∈ S, F x d ≠ 0)
    (silent : ∀ x ∈ S, ∀ j, d < j → j ≤ 2*d → F x j = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, ∀ a, Recurs d a →
      ∃ k ≤ 2*d, δ ≤ |a k - F x k| := by
  obtain ⟨δ,pos,H⟩ := gap (d:=d) hs F hc (fun x hx => anti (last x hx) (silent x hx))
  refine ⟨δ, pos, fun x hx a ha => ?_⟩
  obtain ⟨c, hc', r⟩ := pad ha
  exact H x hx a c ⟨d,le_rfl,hc'⟩ r

theorem integer_gap {r L U : ℝ} (d : ℕ) (hr : 0 < r) (h1 : r < 1) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc L U, ∀ a, Recurs (d+2) a →
      ∃ k ≤ 2*(d+2), δ ≤ |a k - remain x r k| := by
  have hc (i : ℕ) : ContinuousOn (fun x => remain x r i) (Set.Icc L U) := by
    unfold remain
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      have px := hL.trans_le hx.1
      positivity
  obtain ⟨δ,pos,H⟩ := gap (d:=d+2) isCompact_Icc _ hc
    (fun x hx => noKernel (hL.trans_le hx.1) hr h1 (d+2))
  refine ⟨δ, pos, fun x hx a ha => ?_⟩
  obtain ⟨c, hc', rel⟩ := pad ha
  exact H x hx a c ⟨d+2,le_rfl,hc'⟩ rel

def mu (s : ℝ) := 1 + 2 / (Real.exp s + 2)

def aux (d : ℕ) (s : ℝ) (k : ℕ) : ℝ :=
  -(7/240) * (Real.exp (-(s+k))/2 + Real.exp (-2*(s+k))) *
    max (mu (s+k) - mu (d+7/4)) 0

theorem mu_falls : StrictAnti mu := by
  intro a b h
  unfold mu
  apply add_lt_add_right
  exact div_lt_div_of_pos_left (by norm_num) (by positivity)
    (add_lt_add_left (Real.exp_lt_exp.mpr h) _)

theorem three_phase (d : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc (5/4:ℝ) (3/2), ∀ a, Recurs d a →
      ∃ k ≤ 2*d, δ ≤ |a k - aux d s k| := by
  apply periodic_gap isCompact_Icc
  · intro k
    unfold aux mu
    apply Continuous.continuousOn
    fun_prop (disch := intros; positivity)
  · intro s hs
    have above : (0:ℝ) < mu (s+d) - mu (d+7/4) := sub_pos.mpr (mu_falls (by linarith [hs.2]))
    unfold aux
    rw [max_eq_left above.le]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) above.ne'
  · intro s hs j hj _
    have sep : (d:ℝ) + 1 ≤ j := by exact_mod_cast hj
    have below : mu (s+j) - mu (d+7/4) < 0 := sub_neg.mpr (mu_falls (by linarith [hs.1]))
    unfold aux
    rw [max_eq_right below.le, mul_zero]

theorem future_gap {r L U : ℝ} (d : ℕ) (hr : 0 < r) (h1 : r < 1) (hL : 0 < L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Icc L U, ∀ (m : ℕ) (_ : m ≤ d)
    (c : ℕ → ℝ) (_ : c m ≠ 0) (A : ℕ → ℕ → ℝ),
    (∀ k, Annihilator m c (fun i => A i k)) →
    (∀ i, Summable (fun k : ℕ => (k:ℝ) * A i k)) →
    ∀ M N P : ℝ, ∃ l ≤ 2*(d+2),
      δ ≤ |M * (∑' k : ℕ, (k:ℝ) * A l k) + N*r^l + P*(r^2)^l - remain x r l| := by
  obtain ⟨δ,pos,H⟩ := integer_gap (U:=U) d hr h1 hL
  refine ⟨δ,pos,?_⟩
  intro x hx m hm c hc A ha hs M N P
  have hh := add_mode (add_mode (scale_mode (future ha hs) M) N r) P (r^2)
  exact H x hx _ ⟨m+2, by omega, _, by rw [raise_lead,raise_lead];exact hc, hh⟩

/-- The loss from separated residues adds even when their maximizing
indices are selected separately. -/
theorem sum_witnesses (J I : Finset ℕ) (E : ℕ → ℝ) (B n : ℕ)
    (spacing : ∀ i ∈ J, ∀ j ∈ J, i < j → j < i+B)
    (inside : ∀ j ∈ J, ∀ k ≤ n, j + k*B ∈ I)
    {a : ℝ} (ha : 0 ≤ a) (witness : ∀ j ∈ J, ∃ k ≤ n, a ≤ |E (j+k*B)|) :
    J.card * a^2 ≤ ∑ i ∈ I, E i ^ 2 := by
  classical
  have pick (j : ℕ) : ∃ k, j ∈ J → k ≤ n ∧ a ≤ |E (j+k*B)| := by
    by_cases hj : j ∈ J
    · obtain ⟨k,hk,he⟩ := witness j hj
      exact ⟨k, fun _ => ⟨hk,he⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose k hk using pick
  let T (j : ℕ) := j + k j * B
  have distinct (i : ℕ) (hi : i ∈ J) (j : ℕ) (hj : j ∈ J) (lt : i < j) : T i ≠ T j := by
    have gap' := spacing i hi j hj lt
    unfold T
    by_cases h : k i ≤ k j
    · have le := Nat.mul_le_mul_right B h
      omega
    · have le := Nat.mul_le_mul_right B (show k j + 1 ≤ k i by omega)
      rw [Nat.add_mul,one_mul] at le
      omega
  have inj : Set.InjOn T J := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact (distinct i hi j hj h he).elim
    · exact h
    · exact (distinct j hj i hi h he.symm).elim
  have subset : J.image T ⊆ I := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact inside j hj _ (hk j hj).1
  calc
    _ = ∑ _i ∈ J, a^2 := by simp
    _ ≤ ∑ j ∈ J, E (T j) ^ 2 := by
      apply sum_le_sum
      intro j hj
      exact le_trans (pow_le_pow_left₀ ha (hk j hj).2 2) (sq_abs (E (T j))).le
    _ = ∑ i ∈ J.image T, E i ^ 2 := by rw [sum_image inj]
    _ ≤ ∑ i ∈ I, E i ^ 2 := sum_le_sum_of_subset_of_nonneg subset (by intro; intros; exact sq_nonneg _)

theorem additive {C γ h τ e loss m : ℝ} (hC : 0 < C)
    (hh : 0 < h) (small : 2*C*h ≤ γ^2)
    (enough : 1 ≤ m*h) (lower : m*(γ*τ)^2 ≤ loss)
    (upper : loss ≤ C*(e/h+τ^2)) : γ^2/(2*C)*τ^2 ≤ e := by
  have one := mul_le_mul_of_nonneg_right enough (sq_nonneg (γ*τ))
  have two := mul_le_mul_of_nonneg_left (lower.trans upper) hh.le
  have three := mul_le_mul_of_nonneg_right small (sq_nonneg τ)
  rw [show h * (C * (e/h+τ^2)) = C*e + C*h*τ^2 by field_simp] at two
  field_simp
  nlinarith only [one,two,three]

/-- The second-order correction leaves a nonlinear term after removing
the two pure exponential modes. -/
theorem division {x : ℝ} (hx : 0 < x) :
    (x/2+2*x^2)^2 / (x/2+x^2) = x/2+3*x^2+x^3/(1/2+x) := by
  field_simp
  ring

theorem stationary (f p q : ℝ) :
    p^2 / (96*f) + 11*q/128 + 16*(-p^2/(1536*f)-11*q/2048) = 0 := by
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem matching (x Z : ℝ) :
    let Q : ℝ := 63/3200
    let t : ℝ := 1/20
    let U := Q*x/3 + 9*t*Z/2
    let V := Q*x/3 - 7*t*Z/2
    let L := Q+Q*(2/5)*x/3-(65*U+63*V)/160
    let M := Q+2*Q*(2/5)*x/3+(63*U+65*V)/160
    let X := Q+Q*(2/5+3/5/3)*x-(7*U+25*V)/160
    let Y := Q+Q*(2/5+2*(3/5)/3)*x+(25*U+7*V)/160
    M=X ∧ Y=L+t*Z+Q*x := by
  dsimp
  constructor <;> ring

theorem contact (h a b : ℝ) :
    let Q : ℝ := 63/3200
    let t : ℝ := 1/20
    let Z := 7*h/240 * max (a-b) 0
    let U := Q*(-h*a)/3 + 9*t*Z/2
    let margin := h*t*Q*b/3 + t*U
    margin = h*t*Q/3 * max (b-a) 0 ∧ Z*margin = 0 := by
  dsimp
  rcases le_total a b with l|l
  · rw [max_eq_right (sub_nonpos.mpr l), max_eq_left (sub_nonneg.mpr l)]
    constructor <;> ring
  · rw [max_eq_left (sub_nonneg.mpr l), max_eq_right (sub_nonpos.mpr l)]
    constructor <;> ring

#print axioms cauchy
#print axioms noKernel
#print axioms raise_lead
#print axioms raise_eval
#print axioms add_mode
#print axioms scale_mode
#print axioms future
#print axioms kernel_iff
#print axioms gap
#print axioms pad
#print axioms anti
#print axioms periodic_gap
#print axioms integer_gap
#print axioms mu_falls
#print axioms three_phase
#print axioms future_gap
#print axioms sum_witnesses
#print axioms additive
#print axioms division
#print axioms stationary
#print axioms matching
#print axioms contact

end Periodic.Sharpness
end
