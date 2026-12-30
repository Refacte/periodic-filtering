import Growth
import KernelLimit
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace Periodic.PhysicalUpper
open Grid Quartic Physical Bank MeasureTheory Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k : ℕ} {x : Path}
variable {p f : ℝ → ℝ} {Q : Path}

def W (j : ℕ) := 1+(j:ℝ)^2
def weighted (Q : Path) := Summable (fun j => W j * |Q j|)

theorem zero (ha : ∀ i ∈ s, 0 ≤ a i) (l : ι → ℝ)
    (hk : 1 ≤ k) (hx : admits (5*k) x) : build s a l k x 0 = 0 := by
  rw [build,Taper.bank_zero s a l ha hk (Nat.zero_le _),add_zero,hx.1]

theorem cap (ha : ∀ i ∈ s, 0 ≤ a i) (l : ι → ℝ)
    (hx : admits (5*k) x) (j : ℕ) (hj : 5*k ≤ j) :
    |build s a l k x j| ≤ Hat.profile s a l j := by
  have h : 0 ≤ Taper.bank s a l k j :=
    Finset.sum_nonneg fun i hi => (Taper.height_box (ha i hi) (l i) k j).1
  rw [build,hx.2 j hj,zero_add,abs_of_nonneg h]
  exact Finset.sum_le_sum fun i hi => Taper.height_le (ha i hi) (l i) k j

theorem decay (s : Finset ι) (a : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i) :
    Summable (fun j : ℕ => W j * Hat.profile s a l j) := by
  have h : Summable (fun n : ℕ => ∑ i ∈ s,
        (1+((0:ℝ)+n)^2)*(a i*Real.exp (-(l i))^n)) := by
    simpa only [Nat.cast_zero] using
      (summable_sum (s:=s) (fun i hi => Realization.weighted_step (a i) (hl i hi) 0))
  apply h.congr
  intro n
  simp only [W,Hat.profile,Finset.mul_sum,zero_add]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← Real.exp_nat_mul,show -(l i*(n:ℝ)) = (n:ℝ)*(-l i) by ring]

theorem heights (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hx : admits (5*k) x) : weighted (build s a l k x) := by
  unfold weighted
  apply (summable_nat_add_iff (5*k)).mp
  apply Summable.of_nonneg_of_le _ _ (shift (decay s a hl) (5*k))
  · intro i
    unfold W
    positivity
  · intro i
    exact mul_le_mul_of_nonneg_left (cap ha l hx _ (Nat.le_add_left (5*k) i))
      (by unfold W; positivity)

theorem unweight (h : weighted Q) : Summable Q := by
  apply Summable.of_norm_bounded h
  intro i
  rw [Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

theorem drop (h : weighted Q) : Summable (fun j => W (j+1) * |Q j|) := by
  apply Summable.of_nonneg_of_le _ _ (Summable.mul_left 3 h)
  · intro i
    unfold W
    positivity
  · intro i
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simp only [W,Nat.cast_add,Nat.cast_one]
    nlinarith [sq_nonneg ((i:ℝ)-1)]

theorem density (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) :
    weighted (fun j => Physical.R (cells (Hat.profile s a l) j)) := by
  apply Summable.of_nonneg_of_le _ _ (decay s a hl)
  · intro i
    unfold W
    positivity
  · intro i
    apply mul_le_mul_of_nonneg_left _ (by unfold W; positivity)
    have hn : 0 ≤ Physical.R (cells (Hat.profile s a l) i) :=
      intervalIntegral.integral_nonneg zero_le_one (fun t ht =>
        mul_nonneg ht.1 (Theory.positive ha _ _))
    rw [abs_of_nonneg hn]
    let p := Hat.profile s a l
    have hc : Continuous (fun t => t * p ((i:ℝ)+t)) :=
      continuous_id.mul ((Hat.profile_cont _ _ _).comp (continuous_const.add continuous_id))
    have he := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
      (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
      (g:=fun _ : ℝ => p i) (fun t ht =>
        (mul_le_of_le_one_left (Theory.positive ha _ _) ht.2).trans
          (Theory.falling ha hl (le_add_of_nonneg_right ht.1)))
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul] using he

theorem incoming_weight (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hq : weighted Q) : weighted (incoming (cells (Hat.profile s a l)) Q) := by
  unfold weighted
  apply (summable_nat_add_iff 1).mp
  have h := ((drop (density ha hl)).add (shift hq 1)).add (drop hq)
  apply Summable.of_nonneg_of_le _ _ h
  · intro i
    unfold W
    positivity
  · intro i
    simp only [incoming,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by unfold W; positivity)
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

theorem edge_limit (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hq : weighted Q) (hf : Differentiable ℝ f) (hv : LipschitzWith 1 (deriv f)) :
    Tendsto (edge (cells (Hat.profile s a l)) (cells f) Q) atTop (𝓝 0) := by
  have h := Growth.samples (incoming_weight ha hl hq) hf hv
  have he : Summable (fun j : ℕ => Q j * deriv f j) := by
    apply Summable.of_norm_bounded (Summable.mul_left (|deriv f 0| + 1) hq)
    intro i
    rw [Real.norm_eq_abs,abs_mul,← mul_assoc,mul_comm (|Q i|)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold W
    nlinarith [Growth.derivative hv (Nat.cast_nonneg i),
      sq_nonneg ((i:ℝ)-1),mul_nonneg (abs_nonneg (deriv f 0)) (sq_nonneg (i:ℝ))]
  have hs : Summable (edge (cells (Hat.profile s a l)) (cells f) Q) := by
    refine (h.sub he).congr ?_
    intro j
    rw [edge,(shift_deriv hf j 0).deriv]
    simp [cells]
  exact hs.tendsto_atTop_zero

theorem integrate (hp : Continuous p) (hf : Continuous f)
    (hi : IntegrableOn (fun t => f t * p t) (Set.Ioi 0)) :
    Tendsto (fun N => ∑ j ∈ Finset.range N, mass (cells p) (cells f) j) atTop
      (𝓝 (∫ t in Set.Ioi (0:ℝ), f t * p t)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact h.congr (fun n => GlobalSum.identity hp hf n)

theorem mass_sum (hp : Continuous p) (hn : ∀ t, 0 ≤ p t) (hf : Continuous f)
    (hi : IntegrableOn (fun t => f t * p t) (Set.Ioi 0)) :
    HasSum (mass (cells p) (cells f)) (∫ t in Set.Ioi (0:ℝ), f t * p t) := by
  have h₀ : IntegrableOn (fun t => |f t| * p t) (Set.Ioi 0) := by
    unfold IntegrableOn at hi ⊢
    simpa only [abs_mul,abs_of_nonneg (hn _)] using hi.abs
  have h₁ := integrate hp hf.abs h₀
  have h₂ (i : ℕ) : 0 ≤ mass (cells p) (cells (fun x => |f x|)) i :=
    intervalIntegral.integral_nonneg zero_le_one
      (fun _ _ => mul_nonneg (abs_nonneg _) (hn _))
  have h₃ := (hasSum_iff_tendsto_nat_of_nonneg h₂ _).mpr h₁
  have hs : Summable (mass (cells p) (cells f)) := by
    refine Summable.of_norm_bounded h₃.summable ?_
    intro j
    rw [Real.norm_eq_abs,mass]
    apply (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans_eq
    apply intervalIntegral.integral_congr
    intro t _
    simp only [cells,abs_mul,abs_of_nonneg (hn _)]
  have eq := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (integrate hp hf hi)
  rw [← eq]
  exact hs.hasSum

theorem cost_eq (p : ℝ → ℝ) (Q : Path) (j : ℕ) :
    Physical.cost (cells p) Q j = Link.integral p j (Q j) (Q (j+1)) := rfl

theorem coefficient (s : Finset ι) (a l : ι → ℝ) (k : ℕ) (x : Path) (j : ℕ) :
    tap (cells (Hat.profile s a l)) (build s a l k x) j = Realization.coeff s a l k x j :=
  (Link.agreement (Hat.profile_cont s a l) (build s a l k x) j).1

/-- The Peano identity for realized filters, with all convergence
conditions and the exact cellwise bound proved in this theorem. -/
theorem signal (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hx : admits (5*k) x)
    (hf : Differentiable ℝ f) (hv : LipschitzWith 1 (deriv f)) :
    let p := Hat.profile s a l
    let P := cells p
    let F := cells f
    let Q := build s a l k x
    let b := Realization.coeff s a l k x
    Summable (Physical.cost P Q) ∧ Summable (fun j : ℕ => b j * f j) ∧
    Summable (Physical.error P F Q) ∧
    (∀ j, |Physical.error P F Q j| ≤ Physical.cost P Q j) ∧
    (∀ j, Physical.cost P Q j = Link.integral p j (Q j) (Q (j+1))) ∧
    (∫ t in Set.Ioi (0:ℝ), f t * p t) =
      (∑' j : ℕ, b j * f j) + ∑' j, Physical.error P F Q j := by
  let p := Hat.profile s a l
  let P := cells p
  let F := cells f
  let Q := build s a l k x
  let b := Realization.coeff s a l k x
  have hp : Continuous p := Hat.profile_cont _ _ _
  have hz : Q 0 = 0 := zero ha l hk hx
  have hq : weighted Q := heights ha hl hx
  have hc : Summable (Physical.cost P Q) :=
    (KernelLimit.bank ha hl hn).cells Q (unweight hq)
  have ht : Summable (fun j : ℕ => b j * f j) :=
    Growth.samples (Realization.weighted_coeff s a l hl hk hx.2) hf hv
  have hb (j : ℕ) : |Physical.error P F Q j| ≤ Physical.cost P Q j :=
    error_bound hp hf hv hz j
  have he : Summable (Physical.error P F Q) :=
    Summable.of_norm_bounded hc (fun j => by rw [Real.norm_eq_abs]; exact hb j)
  refine ⟨hc,ht,he,hb,cost_eq p Q,?_⟩
  have hm := mass_sum hp (Theory.positive ha l) hf.continuous (Growth.finite ha hl hf hv)
  have eq : (fun j => tap P Q j * F j 0) = fun j : ℕ => b j * f j := by
    ext j
    rw [show tap P Q j = b j from coefficient _ _ _ _ _ _]
    simp [F,cells]
  have ht' : Summable (fun j => tap P Q j * F j 0) := eq.symm ▸ ht
  have hu := Physical.infinite (physical hp hf hv hz) hm.summable ht' he (edge_limit ha hl hq hf hv)
  rw [eq,hm.tsum_eq] at hu
  exact hu

theorem bound (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) (hx : admits (5*k) x)
    (hf : Differentiable ℝ f) (hv : LipschitzWith 1 (deriv f)) :
    |(∫ t in Set.Ioi (0:ℝ), f t * Hat.profile s a l t) -
      ∑' j : ℕ, Realization.coeff s a l k x j * f j| ≤
      ∑' j, Physical.cost (cells (Hat.profile s a l)) (build s a l k x) j := by
  obtain ⟨hc,_,he,hb,_,eq⟩ := signal ha hl hn hk hx hf hv
  rw [eq,add_sub_cancel_left,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm he.norm).trans
    (he.norm.tsum_le_tsum (fun i => by rw [Real.norm_eq_abs];exact hb i) hc)

#print axioms zero
#print axioms cap
#print axioms decay
#print axioms heights
#print axioms unweight
#print axioms drop
#print axioms density
#print axioms incoming_weight
#print axioms edge_limit
#print axioms integrate
#print axioms mass_sum
#print axioms cost_eq
#print axioms coefficient
#print axioms signal
#print axioms bound
end
end Periodic.PhysicalUpper

