import UniCell
import UniBalance
namespace Periodic.UniDirect
noncomputable section
open Grid KernelLimit Filter UniPoint
open scoped Topology
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {D : ℝ} {x : Path} {X : ℕ → Path}

theorem coord (h : Regular p) (D : ℝ) (i : ℕ) :
    Continuous (fun y : Path => row (raw p D) y i) := by
  have hf : Continuous (fun y : Path => Link.integral p i (y i) (y (i+1))) :=
    Attain.continuous_cost (Physical.cells p) i
      (FiniteDual.continuous_cells h.cont (i+1) i (by omega))
  have hp : Continuous (fun y : Path => D * Risk.loss (Moments.weights (Hat.hat p) y i)) := by
    unfold Risk.loss Moments.weights
    fun_prop
  exact hf.add hp

theorem chord (h : Regular p) (hD : 0 ≤ D) (x : Path) (i : ℕ) :
    |x i| ≤ 4 * (row (raw p D) x i + row (raw p D) 0 i) := by
  have hc := (ShapeCore.cell (FiniteDual.continuous_cells h.cont (i+1) i (by omega)) 0 0).cont
  have le (y : Path) : Physical.cost (Physical.cells p) y i ≤ row (raw p D) y i :=
    le_add_of_nonneg_right (mul_nonneg hD (Risk.loss_bounds _).1)
  have h₁ := le x
  have h₂ := le 0
  rw [Physical.by_height] at h₁ h₂
  change Local.normCell (Physical.kernel (Physical.cells p i) 0 0) (x i) (x (i+1)) ≤ _ at h₁
  change Local.normCell (Physical.kernel (Physical.cells p i) 0 0) 0 0 ≤ _ at h₂
  linarith only [Local.left_chord hc (x i) (x (i+1)),h₁,h₂]

theorem compact (h : Regular p) (hD : 0 ≤ D)
    (hf : ∀ n, Infimum.full (X n))
    {a : ℝ} (ht : Tendsto (fun n => Objective.J p (X n) D) atTop (𝓝 a)) :
    ∃ x : Path, ∃ u : ℕ → ℕ, StrictMono u ∧ Tendsto (X ∘ u) atTop (𝓝 x) := by
  obtain ⟨b,hb⟩ := ht.bddAbove_range
  let d := raw p D
  let C := 4*(b+cost d 0)
  have hs : IsCompact (Set.univ.pi (fun _ : ℕ => Set.Icc (-C) C)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hu (n : ℕ) : X n ∈ Set.univ.pi (fun _ : ℕ => Set.Icc (-C) C) := by
    intro i _
    apply abs_le.mp
    apply (chord h hD (X n) i).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hh : cost d (X n) ≤ b := by
      rw [show cost d (X n) = _ from price h D (hf n).1]
      exact hb (Set.mem_range_self n)
    exact add_le_add (((rows h D (hf n).1).le_tsum i (fun j _ =>
      KernelLimit.positive hD p (X n) j)).trans hh)
      ((rows h D (x:=0) summable_zero).le_tsum i (fun j _ => KernelLimit.positive hD p 0 j))
  obtain ⟨x,_,u,hu',hv⟩ := hs.tendsto_subseq hu
  exact ⟨x,u,hu',hv⟩

theorem fatou (h : Regular p) (hD : 0 ≤ D) (hf : ∀ n, Infimum.full (X n))
    (ht : Tendsto (fun n => Objective.J p (X n) D) atTop (𝓝 (Objective.optimum p Infimum.full D)))
    (hu : Tendsto X atTop (𝓝 x)) :
    Infimum.full x ∧ Objective.J p x D = Objective.optimum p Infimum.full D := by
  let d := raw p D
  have z : x 0 = 0 := tendsto_nhds_unique (tendsto_pi_nhds.mp hu 0)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hf n).2.symm))
  have v (m : ℕ) :
      ∑ j ∈ Finset.range m, row d x j ≤ Objective.optimum p Infimum.full D := by
    have hc : Continuous (fun y : Path => ∑ j ∈ Finset.range m, row d y j) :=
      continuous_finset_sum _ (fun j _ => coord h D j)
    apply le_of_tendsto_of_tendsto ((hc.tendsto x).comp hu) ht
    filter_upwards with n
    rw [← price h D (hf n).1]
    exact (rows h D (hf n).1).sum_le_tsum _ (fun j _ => KernelLimit.positive hD p (X n) j)
  have hs : Summable (row d x) := summable_of_sum_range_le (KernelLimit.positive hD p x) v
  have hx : Infimum.full x := by
    refine ⟨Summable.of_norm_bounded ((hs.add (rows h D (x:=0) summable_zero)).mul_left 4)
      (fun i => ?_),z⟩
    rw [Real.norm_eq_abs]
    exact chord h hD x i
  refine ⟨hx,le_antisymm ?_ (UniCell.lower h hD hx)⟩
  rw [← price h D hx.1]
  exact hs.tsum_le_of_sum_range_le v

theorem records (h : Regular p) (hD : 0 ≤ D) (n : ℕ) :
    ∃ x z : Path, Infimum.full x ∧ Frame.Stationary (Physical.cells p) (n+1) D x z ∧
      (∀ i, z i ∈ Set.Icc (-D) 0) ∧
      Objective.J p x D ≤ FiniteDual.optimum p (n+1) D +
        rest (row (raw p D) 0) (n+1) := by
  obtain ⟨y,_,hy,_,_,_,_,hv⟩ := FiniteDual.strong (N:=n+1) (by omega)
    h.cont (fun t _ => h.pos t) hD
  obtain ⟨_,_,hg,_,hm⟩ := hv D (min_le_left _ _) le_rfl
  obtain ⟨w,hw⟩ := KKT.pair hD (FiniteDual.continuous_cells h.cont (n+1))
    (fun _ _ _ _ => h.pos _) hy hm
  let z : Path := fun i => w (min i (n+1))
  have hz (i : ℕ) (hi : i ≤ n+1) : z i = w i := by simp [z,min_eq_left hi]
  have hf := Exhaustion.finite hy
  refine ⟨y,z,⟨hf,hy.1⟩,⟨hy,?_,?_,?_⟩,fun _ => hw.box _ (min_le_right _ _),?_⟩
  · intro i hi
    rw [hz i hi]
    exact hw.box _ hi
  · intro i hi
    rw [hz i hi]
    exact hw.active _ hi
  · intro i hi hj
    rw [hz (i-1) (by omega),hz (i+1) (by omega),hz i hj.le]
    exact hw.balance _ hi hj
  · have e : FiniteDual.optimum p (n+1) D = Frame.J (Physical.cells p) (n+1) D y :=
      hg.csSup_eq
    rw [← price h D hf,e,KernelLimit.split h.cont D hy]
    exact extension h hD hy

theorem exists_limit (h : Regular p) (hD : 0 ≤ D) :
    ∃ x z : Path, Infimum.full x ∧ Objective.J p x D = Objective.optimum p Infimum.full D ∧
      Limit p x z := by
  choose X Z hs using records h hD
  have hf (n : ℕ) := (hs n).1
  have ht : Tendsto (fun n => Objective.J p (X n) D) atTop
      (𝓝 (Objective.optimum p Infimum.full D)) := by
    have tq := (exhaustion h hD).comp (tendsto_add_atTop_nat 1)
    have tr : Tendsto (fun n => rest (row (raw p D) 0) (n+1)) atTop (𝓝 0) :=
      (tendsto_sum_nat_add (row (raw p D) 0)).comp (tendsto_add_atTop_nat 1)
    have ta := tq.add tr
    rw [add_zero] at ta
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ta
      (Eventually.of_forall fun n => UniCell.lower h hD (hf n))
      (Eventually.of_forall fun n => (hs n).2.2.2)
  obtain ⟨x,u,hu,tx⟩ := compact h hD hf ht
  have cm : IsCompact (Set.univ.pi (fun _ : ℕ => Set.Icc (-D) 0)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨z,_,v,hv,tz⟩ := cm.tendsto_subseq (x:=Z ∘ u) (fun n i _ => (hs (u n)).2.2.1 i)
  obtain ⟨hx,e⟩ := fatou h hD (fun n => hf (u n)) (ht.comp hu.tendsto_atTop) tx
  refine ⟨x,z,hx,e,?_⟩
  exact UniBalance.contacts h ((tendsto_add_atTop_nat 1).comp
    (hu.tendsto_atTop.comp hv.tendsto_atTop)) (tx.comp hv.tendsto_atTop) tz
    (fun n => (hs (u (v n))).2.1)

theorem existsUnique (h : Regular p) (hD : 0 ≤ D) :
    ∃! x : Path, Infimum.full x ∧ Objective.J p x D = Objective.optimum p Infimum.full D := by
  obtain ⟨x,z,hx,e,g⟩ := exists_limit h hD
  exact ⟨x,⟨hx,e⟩,fun _ hy => (UniCell.unique h hD g hx hy.1 e hy.2).symm⟩

theorem bank {ι : Type*} {s : Finset ι} {a l : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hD : 0 ≤ D) :
    ∃! x : Path, Infimum.full x ∧ Objective.J (Hat.profile s a l) x D =
      Objective.optimum (Hat.profile s a l) Infimum.full D :=
  existsUnique (KernelLimit.bank ha hl hn) hD

#print axioms coord
#print axioms chord
#print axioms compact
#print axioms fatou
#print axioms records
#print axioms exists_limit
#print axioms existsUnique
#print axioms bank
end
end Periodic.UniDirect
