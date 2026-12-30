import UniPoint
namespace Periodic.UniBalance
noncomputable section
open MeasureTheory Frame Grid KernelLimit Set Filter UniPoint
open scoped Topology
set_option maxHeartbeats 1800000

variable {p : ℝ → ℝ} {x z : Path} {D : ℝ} {X Z : ℕ → Path} {N : ℕ → ℕ}

theorem pass (h : Regular p) (hx : Tendsto X atTop (𝓝 x)) (i : ℕ)
    {w : ℝ → ℝ} (hw : Continuous w) :
    Tendsto (fun n => ∫ t in (0:ℝ)..1, w t *
      sg (Physical.kernel (Physical.cells p i) (X n i) (X n (i+1)) t)) atTop
    (𝓝 (∫ t in (0:ℝ)..1, w t *
      sg (Physical.kernel (Physical.cells p i) (x i) (x (i+1)) t))) := by
  let K := fun (y : Path) => Physical.kernel (Physical.cells p i) (y i) (y (i+1))
  have hc : Continuous (Physical.cells p i) :=
    FiniteDual.continuous_cells h.cont (i+1) i (by omega)
  have hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < Physical.cells p i t := fun _ _ => h.pos _
  have hn : ∀ y, Continuous (K y) := fun y => (ShapeCore.cell hc (y i) (y (i+1))).cont
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t => |w t|)
  · exact Eventually.of_forall fun n =>
      (ShapeInt.integrable (hn (X n)) hw 0 1).1.aestronglyMeasurable
  · filter_upwards with n
    filter_upwards with t
    simp only [Real.norm_eq_abs,abs_mul,sg]
    split <;> simp
  · exact (hw.abs.intervalIntegrable _ _).1
  · filter_upwards [ShapeCore.nonzero hc hp (x i) (x (i+1))] with t ht
    have ct : Continuous (fun y : Path => K y t) := by
      unfold K Physical.kernel
      fun_prop
    have v := (ct.tendsto x).comp hx
    change Tendsto (fun n => w t * sg (K (X n) t)) atTop (𝓝 (w t * sg (K x t)))
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne (show K x t ≠ 0 from ht) with hl|hr
    · filter_upwards [v.eventually (gt_mem_nhds hl)] with n e
      change K (X n) t < 0 at e
      rw [sg,sg,if_pos hl,if_pos e]
    · filter_upwards [v.eventually (lt_mem_nhds hr)] with n e
      change 0 < K (X n) t at e
      rw [sg,sg,if_neg hr.not_gt,if_neg e.not_gt]

/-- Isolation passes to the limit in its weak form. Strict neighbor
positivity is recovered from the balance, not by closedness. -/
theorem contacts (h : Regular p) (hn : Tendsto N atTop atTop)
    (hx : Tendsto X atTop (𝓝 x)) (hz : Tendsto Z atTop (𝓝 z))
    (hs : ∀ n, Stationary (Physical.cells p) (N n) D (X n) (Z n)) : Limit p x z := by
  have lawN (n : ℕ) := Dual.lawful (FiniteDual.continuous_cells h.cont (N n))
    (fun _ _ _ _ => h.pos _) (X n)
  have xx := tendsto_pi_nhds.mp hx
  have zz := tendsto_pi_nhds.mp hz
  refine ⟨tendsto_nhds_unique (xx 0) (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hs n).ends.1.symm)),?_,?_,?_,?_⟩
  · apply tendsto_nhds_unique (zz 0)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hn.eventually (eventually_ge_atTop 1)] with n e
    exact (Contacts.endpoints (hs n) (lawN n) e).1.symm
  · intro i
    apply le_of_tendsto (zz i)
    filter_upwards [hn.eventually (eventually_ge_atTop i)] with n e
    exact ((hs n).box i e).2
  · intro i hi
    have hv : ∀ᶠ n in atTop, X n i ≤ 0 ∧ Z n (i-1) = 0 ∧ Z n (i+1) = 0 := by
      filter_upwards [hn.eventually (eventually_ge_atTop i),
        hn.eventually (eventually_ge_atTop 1), (zz i).eventually (gt_mem_nhds hi)] with n e m f
      have u := Isolate.isolate (hs n) (lawN n) m e f
      exact ⟨(Contacts.depressed (hs n) (lawN n) m e f).le,u.2.2.1,u.2.2.2.1⟩
    exact ⟨le_of_tendsto (xx i) (hv.mono fun _ t => t.1),
      tendsto_nhds_unique (zz (i-1)) (tendsto_const_nhds.congr' (hv.mono fun _ t => t.2.1.symm)),
      tendsto_nhds_unique (zz (i+1)) (tendsto_const_nhds.congr' (hv.mono fun _ t => t.2.2.symm))⟩
  · intro i hi
    have a : Tendsto (fun n => A (Physical.cells p) (X n) i) atTop
        (𝓝 (A (Physical.cells p) x i)) := pass h hx i (continuous_const.sub continuous_id')
    have b : Tendsto (fun n => B (Physical.cells p) (X n) (i-1)) atTop
        (𝓝 (B (Physical.cells p) x (i-1))) := pass h hx (i-1) continuous_id'
    apply tendsto_nhds_unique (((zz (i-1)).add (zz (i+1))).sub ((zz i).const_mul 2))
    apply (b.add a).congr'
    filter_upwards [hn.eventually (eventually_gt_atTop i)] with n e
    exact ((hs n).balance i hi e).symm

#print axioms pass
#print axioms contacts
end
end Periodic.UniBalance
