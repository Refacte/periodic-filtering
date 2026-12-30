import FaceRestore
import UniDirect
namespace Periodic.FacePhysical
noncomputable section
open Grid Physical Frame UniCell Set FaceCell FaceEnergy FaceRestore
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z d : Path} {l r : ℕ} {C : Set ℕ}

open Filter UniDirect KernelLimit
open scoped Topology
def slack (p : ℝ → ℝ) (x z : Path) :=
  ∀ i, 0 ≤ tapAt p x i ∧ tapAt p x i * z i = 0

theorem clean (h : Regular p) {n : ℕ} (s : Stationary (cells p) n (1/16) x z)
    (i : ℕ) (hi : i < n) :
    0 ≤ tapAt p x i ∧ tapAt p x i * z i = 0 := by
  have law := Dual.lawful (FiniteDual.continuous_cells h.cont n)
    (fun _ _ _ _ => h.pos _) x
  have st := Isolate.strict s law (by omega) hi.le
  have a := s.active i hi.le
  rw [KernelLimit.before h.cont s.ends.1 hi] at a
  change tapAt p x i * z i = (1/16) * Risk.loss (tapAt p x i) at a
  have b : 0 ≤ tapAt p x i := by
    by_contra! e
    rw [Risk.loss,max_eq_left (neg_nonneg.mpr e.le)] at a
    have t := mul_neg_of_neg_of_pos e (show 0 < z i + 1/16 by linarith only [st])
    linarith only [a,t]
  exact ⟨b,by simpa [Risk.loss,max_eq_right (neg_nonpos.mpr b)] using a⟩

theorem transfer (h : Regular p) {X Z : ℕ → Path} {N : ℕ → ℕ}
    (hn : Tendsto N atTop atTop)
    (hx : Tendsto X atTop (𝓝 x)) (hz : Tendsto Z atTop (𝓝 z))
    (hs : ∀ n, Stationary (cells p) (N n) (1/16) (X n) (Z n)) :
    slack p x z := by
  intro i
  have c : Continuous (fun u => tapAt p u i) := by
    unfold tapAt Moments.weights
    fun_prop
  have t := (c.tendsto _).comp hx
  have e := hn.eventually (eventually_gt_atTop i)
  refine ⟨ge_of_tendsto t (e.mono fun n u => (clean h (hs n) i u).1),?_⟩
  apply tendsto_nhds_unique (t.mul (tendsto_pi_nhds.mp hz i))
  exact tendsto_const_nhds.congr' (e.mono fun n u => (clean h (hs n) i u).2.symm)

theorem plateau (h : Regular p) :
    ∃ x z : Path, Infimum.full x ∧ Objective.J p x (1/16) = Objective.optimum p Infimum.full (1/16) ∧
      UniPoint.Limit p x z ∧ slack p x z := by
  have hD : (0:ℝ) ≤ 1/16 := by norm_num
  choose X Z hs using records h hD
  have hf (n : ℕ) := (hs n).1
  have ht : Tendsto (fun n => Objective.J p (X n) (1/16)) atTop
      (𝓝 (Objective.optimum p Infimum.full (1/16))) := by
    have tq := (exhaustion h hD).comp (tendsto_add_atTop_nat 1)
    have tr : Tendsto (fun n => rest (Grid.row (raw p (1/16)) 0) (n+1)) atTop (𝓝 0) :=
      (tendsto_sum_nat_add (Grid.row (raw p (1/16)) 0)).comp (tendsto_add_atTop_nat 1)
    have ta := tq.add tr
    rw [add_zero] at ta
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ta
      (Eventually.of_forall fun n => UniCell.lower h hD (hf n))
      (Eventually.of_forall fun n => (hs n).2.2.2)
  obtain ⟨x,u,hu,tx⟩ := compact h hD hf ht
  have cm : IsCompact (Set.univ.pi (fun _ : ℕ => Set.Icc (-(1/16:ℝ)) 0)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨z,_,v,hv,tz⟩ := cm.tendsto_subseq (x:=Z ∘ u) (fun n i _ => (hs (u n)).2.2.1 i)
  obtain ⟨hx,e⟩ := fatou h hD (fun n => hf (u n)) (ht.comp hu.tendsto_atTop) tx
  refine ⟨x,z,hx,e,?_,?_⟩
  · exact UniBalance.contacts h ((tendsto_add_atTop_nat 1).comp
      (hu.tendsto_atTop.comp hv.tendsto_atTop)) (tx.comp hv.tendsto_atTop) tz
      (fun n => (hs (u (v n))).2.1)

  · exact transfer h ((tendsto_add_atTop_nat 1).comp
      (hu.tendsto_atTop.comp hv.tendsto_atTop)) (tx.comp hv.tendsto_atTop) tz
      (fun n => (hs (u (v n))).2.1)


#print axioms clean
#print axioms transfer
#print axioms plateau
end
end Periodic.FacePhysical
