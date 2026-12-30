import Horizon
import Extend
import KernelLimit
import MonoClip

namespace Periodic.RecordLimit
noncomputable section
open Horizon Bowl Set MeasureTheory Filter
open scoped Topology
variable {p : ℝ → ℝ} {D : ℝ} {N : ℕ}
set_option maxHeartbeats 2200000

theorem exact_extension (hp : Density p) (hd : 0 ≤ D) (hn : 1 ≤ N) :
    ∃ g, admissible D g ∧ (∀ j : ℕ, N ≤ j → g j = 0) ∧
      (∫ x in (0:ℝ)..(N:ℝ), g x * p x) = FiniteDual.optimum p N D := by
  obtain ⟨_,f,_,_,he,hz,hi,h⟩ := FiniteDual.strong hn hp.cont (fun x hx => hp.pos x hx.1) hd
  obtain ⟨hf,ev,hw,_⟩ := h D (min_le_left _ _) le_rfl
  have h0 : f ((↑(N-1:ℕ)):ℝ) = 0 := by
    apply le_antisymm (hz (N-1) (by omega)).2
    by_contra! hneg
    have b := (hi (N-1) (by omega) hneg).2.1
    omega
  obtain ⟨g,hg,hl,hb,hg',ht⟩ := Extend.extend hn hf he h0
  refine ⟨g,⟨hg,hl,hb⟩,ht,?_⟩
  rw [FiniteDual.optimum,hw.csSup_eq,← ev]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (Nat.cast_nonneg _)]
  exact fun x hx => by dsimp; rw [hg' x hx]

/-- Two-sided effective exhaustion. The price of the tail is independent of the noise width. -/
theorem error (hp : Density p) (hd : 0 ≤ D) (hn : 1 ≤ N) :
    |FiniteDual.optimum p N D - value p D| ≤ tail p N / 8 := by
  obtain ⟨g,hg,hz,e⟩ := exact_extension hp hd hn
  have hlow := (refund hp hg hz).trans (below hp hg)
  rw [e] at hlow
  have hu : value p D ≤ FiniteDual.optimum p N D + tail p N / 8 := by
    apply csSup_le (nonempty hd p)
    rintro _ ⟨f,hf,rfl⟩
    apply (price hp hf N).trans
    apply add_le_add_left
    obtain ⟨_,_,_,_,_,_,_,h⟩ := FiniteDual.strong hn hp.cont (fun x hx => hp.pos x hx.1) hd
    obtain ⟨_,_,hw,_⟩ := h D (min_le_left _ _) le_rfl
    rw [FiniteDual.optimum,hw.csSup_eq]
    exact hw.2 ⟨f,⟨hf.1,hf.2.1,fun i _ => hf.2.2 i⟩,rfl⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem converges (hp : Density p) (hd : 0 ≤ D) :
    Tendsto (fun n => FiniteDual.optimum p n D) atTop (𝓝 (value p D)) := by
  have ht := (vanishes hp).div_const 8
  rw [zero_div] at ht
  have a := (tendsto_const_nhds (x:=value p D)).sub ht
  have b := (tendsto_const_nhds (x:=value p D)).add ht
  rw [sub_zero] at a
  rw [add_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
  · filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [(abs_le.mp (error hp hd hn)).1]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    linarith [(abs_le.mp (error hp hd hn)).2]

theorem clipped (hp : Density p) (hd : 0 ≤ D) :
    value p D = value p (min D (1/16)) := by
  apply tendsto_nhds_unique (converges hp hd)
  refine (converges hp (le_min hd (by norm_num : (0:ℝ) ≤ 1/16))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (FiniteDual.clipping hn hp.cont (fun t ht => hp.pos t ht.1) hd).symm

theorem decreasing (hp : Density p) (hd : 0 ≤ D) (hm : AntitoneOn p (Ici 0))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/10)) (he : MonoRoot.F t = 0) :
    value p D = value p (min D (t^2)) := by
  apply tendsto_nhds_unique (converges hp hd)
  refine (converges hp (le_min hd (sq_nonneg t))).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (MonoClip.clipping hn hp.cont (fun x hx => hp.pos x hx.1) hd
    (fun _ hu _ hv huv => hm hu.1 hv.1 huv) ht he).symm

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ}

theorem identify (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hd : 0 ≤ D) :
    value (Hat.profile s a l) D = Objective.optimum (Hat.profile s a l) Infimum.full D :=
  tendsto_nhds_unique (converges (bank ha hl hn) hd) (KernelLimit.converges ha hl hn hd)

theorem effective (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hd : 0 ≤ D) (hN : 1 ≤ N) :
    |FiniteDual.optimum (Hat.profile s a l) N D -
      Objective.optimum (Hat.profile s a l) Infimum.full D| ≤
      (∑ i ∈ s, (a i/l i)*Real.exp (-(l i*N))) / 8 := by
  rw [← identify ha hl hn hd,← Balance.tail hl a N]
  exact error (bank ha hl hn) hd hN

#print axioms exact_extension
#print axioms error
#print axioms converges
#print axioms clipped
#print axioms decreasing
#print axioms identify
#print axioms effective
end
end Periodic.RecordLimit
