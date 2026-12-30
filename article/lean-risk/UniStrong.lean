import UniDirect
namespace Periodic.UniStrong
noncomputable section
open Grid KernelLimit Filter UniDirect Finset
open scoped Topology
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {D : ℝ} {x : Path} {X : ℕ → Path}

def gap (x y : Path) := ∑' i, |x i-y i|

theorem pointwise (h : Regular p) (hD : 0 ≤ D) (hf : ∀ n, Infimum.full (X n))
    (ht : Tendsto (fun n => Objective.J p (X n) D) atTop (𝓝 (Objective.optimum p Infimum.full D)))
    (hx : Infimum.full x) (he : Objective.J p x D = Objective.optimum p Infimum.full D) :
    Tendsto X atTop (𝓝 x) := by
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨y,v,hv,ty⟩ := compact h hD (fun n => hf (u n)) (ht.comp hu)
  have hy := fatou h hD (fun n => hf (u (v n))) ((ht.comp hu).comp hv.tendsto_atTop) ty
  have eq := (existsUnique h hD).unique hy ⟨hx,he⟩
  rw [← eq]
  exact ⟨v,ty⟩

/-- A discrete tightness argument. Convergence of the majorant sums prevents
a positive amount of the error escaping down the record. -/
theorem tight {U V : ℕ → Path} {u : Path}
    (hU : ∀ n, Summable (U n)) (hV : ∀ n, Summable (V n)) (hu : Summable u)
    (hb : ∀ n i, 0 ≤ V n i ∧ V n i ≤ U n i)
    (hp : ∀ i, Tendsto (fun n => U n i - V n i) atTop (𝓝 (u i)))
    (ht : Tendsto (fun n => ∑' i, U n i) atTop (𝓝 (∑' i, u i))) :
    Tendsto (fun n => ∑' i, V n i) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb'
    exact Eventually.of_forall fun n => hb'.trans_le (tsum_nonneg fun i => (hb n i).1)
  intro b hb'
  let c := ∑' i, u i
  obtain ⟨m,hm⟩ := (hu.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (show c-b/2 < ∑' i, u i by unfold c;linarith))).exists
  have hy : Tendsto (fun n => ∑ i ∈ range m, (U n i-V n i)) atTop (𝓝 (∑ i ∈ range m, u i)) :=
    tendsto_finset_sum _ (fun i _ => hp i)
  filter_upwards [hy.eventually (lt_mem_nhds hm),
    ht.eventually (gt_mem_nhds (show ∑' i, u i < c+b/2 by unfold c;linarith))] with n h₁ h₂
  have e := ((hU n).sub (hV n)).sum_le_tsum (range m) (fun i _ => sub_nonneg.mpr (hb n i).2)
  rw [(hU n).tsum_sub (hV n)] at e
  linarith only [e,h₁,h₂]

theorem heights (h : Regular p) (hD : 0 ≤ D) (hf : ∀ n, Infimum.full (X n))
    (ht : Tendsto (fun n => Objective.J p (X n) D) atTop (𝓝 (Objective.optimum p Infimum.full D)))
    (hx : Infimum.full x) (he : Objective.J p x D = Objective.optimum p Infimum.full D) :
    Tendsto (fun n => gap (X n) x) atTop (𝓝 0) := by
  let d := raw p D
  let u : Path → Path := fun y i => 4*(row d y i + row d 0 i)
  have su (y : Path) (hy : Infimum.full y) : Summable (u y) :=
    ((rows h D hy.1).add (rows h D (x:=0) summable_zero)).mul_left 4
  have eu (y : Path) (hy : Infimum.full y) :
      ∑' i, u y i = 4*(Objective.J p y D + Objective.J p 0 D) := by
    unfold u d
    rw [tsum_mul_left,(rows h D hy.1).tsum_add (rows h D (x:=0) summable_zero),
      ← price h D hy.1,← price h D (x:=0) summable_zero]
    rfl
  have hu : Tendsto (fun n => ∑' i, u (X n) i) atTop (𝓝 (∑' i, u x i)) := by
    rw [eu x hx,he]
    exact ((ht.add_const _).const_mul 4).congr'
      (Eventually.of_forall fun n => (eu (X n) (hf n)).symm)
  have hw := pointwise h hD hf ht hx he
  refine tight (U:=fun n i => u (X n) i+u x i) (V:=fun n i => |X n i-x i|)
    (u:=fun i => u x i+u x i) (fun n => (su _ (hf n)).add (su _ hx))
    (fun n => ((hf n).1.sub hx.1).abs) ((su _ hx).add (su _ hx)) ?_ ?_ ?_
  · intro n i
    exact ⟨abs_nonneg _,(abs_sub _ _).trans (add_le_add
      (chord h hD _ _) (chord h hD _ _))⟩
  · intro i
    have t : Tendsto (fun n => u (X n) i) atTop (𝓝 (u x i)) :=
      ((((coord h D i).tendsto x).comp hw).add_const _).const_mul 4
    simpa only [sub_self,abs_zero,sub_zero] using
      (t.add_const (u x i)).sub (((tendsto_pi_nhds.mp hw i).sub_const (x i)).abs)
  · rw [(su _ hx).tsum_add (su _ hx)]
    exact (hu.add_const _).congr'
      (Eventually.of_forall fun n => ((su _ (hf n)).tsum_add (su _ hx)).symm)

theorem weight_bound {M y : Path} (hm : Summable M)
    (hx : Infimum.full x) (hy : Infimum.full y) :
    gap (Moments.weights M x) (Moments.weights M y) ≤ 4 * gap x y := by
  let f := fun i => |x i-y i|
  have hz : f 0 = 0 := by simp [f,hx.2,hy.2]
  have hs : HasSum f (gap x y) := (hx.1.sub hy.1).abs.hasSum
  have hh := (((hs.mul_left 2).add (Moments.left hs hz)).add (Moments.right hs hz))
  have ht := ((Link.taps hx.1 hm).sub (Link.taps hy.1 hm)).abs
  refine (ht.tsum_le_tsum ?_ hh.summable).trans (hh.tsum_eq.trans_le (by linarith))
  intro i
  change |Moments.weights M x i - Moments.weights M y i| ≤ 2*f i+f (i-1)+f (i+1)
  have e : Moments.weights M x i - Moments.weights M y i =
      2*(x i-y i)-(x (i-1)-y (i-1))-(x (i+1)-y (i+1)) := by
    unfold Moments.weights
    ring
  rw [e]
  apply (abs_sub _ _).trans
  refine add_le_add ?_ le_rfl
  exact (abs_sub _ _).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)])

theorem taps (h : Regular p) (hD : 0 ≤ D) (hf : ∀ n, Infimum.full (X n))
    (ht : Tendsto (fun n => Objective.J p (X n) D) atTop (𝓝 (Objective.optimum p Infimum.full D)))
    (hx : Infimum.full x) (he : Objective.J p x D = Objective.optimum p Infimum.full D) :
    Tendsto (fun n => gap (Moments.weights (Hat.hat p) (X n))
      (Moments.weights (Hat.hat p) x)) atTop (𝓝 0) := by
  have r := (heights h hD hf ht hx he).const_mul 4
  rw [mul_zero] at r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    (Eventually.of_forall fun _ => tsum_nonneg fun _ => abs_nonneg _)
    (Eventually.of_forall fun n => weight_bound h.hats (hf n) hx)

theorem penalty_le {b c : Path} (hb : Summable b) (hc : Summable c) :
    Risk.penalty b ≤ Risk.penalty c + gap b c := by
  have hf := (hb.sub hc).abs
  have h₀ := Risk.summable_loss hc
  unfold Risk.penalty gap
  rw [← h₀.tsum_add hf]
  refine (Risk.summable_loss hb).tsum_le_tsum ?_ (h₀.add hf)
  intro i
  change Risk.loss (b i) ≤ Risk.loss (c i) + |b i - c i|
  exact (Exhaustion.last (b i) (b i-c i)).trans_eq (by rw [sub_sub_cancel])

theorem penalty_abs {b c : Path} (hb : Summable b) (hc : Summable c) :
    |Risk.penalty b-Risk.penalty c| ≤ gap b c := by
  have he : gap c b = gap b c := tsum_congr (fun _ => abs_sub_comm _ _)
  rw [abs_sub_le_iff]
  have e := penalty_le hc hb
  rw [he] at e
  exact ⟨by linarith [penalty_le hb hc],by linarith⟩

theorem loss (h : Regular p) (hD : 0 ≤ D) (hf : ∀ n, Infimum.full (X n))
    (ht : Tendsto (fun n => Objective.J p (X n) D) atTop (𝓝 (Objective.optimum p Infimum.full D)))
    (hx : Infimum.full x) (he : Objective.J p x D = Objective.optimum p Infimum.full D) :
    Tendsto (fun n => Risk.penalty (Moments.weights (Hat.hat p) (X n))) atTop
      (𝓝 (Risk.penalty (Moments.weights (Hat.hat p) x))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (taps h hD hf ht hx he) (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun n => penalty_abs (Link.taps (hf n).1 h.hats) (Link.taps hx.1 h.hats))

#print axioms pointwise
#print axioms tight
#print axioms heights
#print axioms weight_bound
#print axioms taps
#print axioms penalty_le
#print axioms penalty_abs
#print axioms loss
end
end Periodic.UniStrong
