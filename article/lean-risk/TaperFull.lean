import TaperRaw
import RecordLimit

namespace Periodic.TaperFull
noncomputable section
open FiniteDual Grid MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 2500000

variable {p f : ℝ → ℝ} {D : ℝ} {N : ℕ}

theorem finite_witness (hn : 1 ≤ N) (hp : Continuous p)
    (hq : ∀ t ∈ Ioo (0:ℝ) N, 0 < p t) (hm : AntitoneOn p (Icc (0:ℝ) N))
    (hc : ConvexOn ℝ (Icc (0:ℝ) N) p) (hd : 0 ≤ D) :
    ∃ f, feasible N D f ∧ IsGreatest (outputs p N D) (∫ t in (0:ℝ)..(N:ℝ), f t * p t) ∧
      ∀ i ≤ N, i+2 ≠ N → -(3/2000:ℝ) < f i := by
  obtain ⟨f,hf,hg,hz⟩ := TaperDepth.witness hn hp hq hm hd
  refine ⟨f,hf,hg,?_⟩
  intro i hi h
  apply hz i hi
  intro hs
  exact TaperRaw.protect hp hc (by omega)
    (hq _ ⟨by exact_mod_cast (Nat.succ_pos i),by exact_mod_cast hs⟩) hm

theorem upper (hf : feasible N D f) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) N) :
    f t ≤ 1/8 := by
  have e : ⌊t⌋₊ < N := by
    exact_mod_cast ((Nat.floor_le ht.1.le).trans_lt ht.2)
  have ha := (hf.2.2 ⌊t⌋₊ e.le).2
  have hb : f ((⌊t⌋₊:ℝ)+1) ≤ 0 := by simpa using (hf.2.2 (⌊t⌋₊+1) e).2
  have h := Bowl.cell hf.1 hf.2.1 (Nat.floor_le ht.1.le) (Nat.lt_floor_add_one t).le ha hb
  linarith only [h,sq_nonneg (t-(⌊t⌋₊:ℝ)-1/2)]

/-- Discard the last three cells. At all retained samples the exception
i+2=N+3 is impossible. The discarded part costs at most its mass divided by eight. -/
theorem price (hn : 1 ≤ N) (hp : Horizon.Density p)
    (hm : AntitoneOn p (Ici 0)) (hc : ConvexOn ℝ (Ici 0) p) (hd : 0 ≤ D) :
    optimum p (N+3) D ≤ optimum p N (min D (3/2000)) + Horizon.tail p N/8 := by
  have hq : ∀ M : ℕ, ∀ t ∈ Ioo (0:ℝ) M, 0 < p t := fun _ t ht => hp.pos t ht.1
  obtain ⟨f,hf,hg,hz⟩ := finite_witness (show 1 ≤ N+3 by omega) hp.cont (hq _)
    (hm.mono Icc_subset_Ici_self) (hc.subset Icc_subset_Ici_self (convex_Icc _ _)) hd
  have hv : feasible N (min D (3/2000)) f := by
    refine ⟨hf.1,hf.2.1,fun i hi => ⟨?_,(hf.2.2 i (by omega)).2⟩⟩
    rcases le_total D (3/2000) with he|he
    · rw [min_eq_left he]
      exact (hf.2.2 i (by omega)).1
    · rw [min_eq_right he]
      exact (hz i (by omega) (by omega)).le
  obtain ⟨_,_,hg',_⟩ := TaperDepth.witness hn hp.cont (hq _) (hm.mono Icc_subset_Ici_self)
    (le_min hd (by norm_num : (0:ℝ) ≤ 3/2000))
  have hi := hg'.2 ⟨f,hv,rfl⟩
  have h₀ := hp.finite.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg (α:=ℝ) N))
  have h₁ := hp.finite.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg (α:=ℝ) (N+3)))
  have h₂ := intervalIntegral.integral_interval_add_Ioi h₀ h₁
  have h₃ : 0 ≤ ∫ t in Ioi (↑(N+3:ℕ):ℝ), p t :=
    setIntegral_nonneg measurableSet_Ioi
      (fun t ht => (hp.pos t ((Nat.cast_nonneg (N+3)).trans_lt ht)).le)
  have hfp : Continuous (fun t => f t * p t) := hf.1.continuous.mul hp.cont
  have hle : (N:ℝ) ≤ (↑(N+3:ℕ):ℝ) := by exact_mod_cast Nat.le_add_right N 3
  have h₄ : (∫ t in (N:ℝ)..(↑(N+3:ℕ):ℝ), f t * p t) ≤
      ∫ t in (N:ℝ)..(↑(N+3:ℕ):ℝ), (1/8)*p t := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hle (hfp.intervalIntegrable _ _)
      ((hp.cont.intervalIntegrable _ _).const_mul _)
    intro t ht
    have e := (Nat.cast_nonneg N).trans_lt ht.1
    exact mul_le_mul_of_nonneg_right (upper hf ⟨e,ht.2⟩) (hp.pos t e).le
  rw [intervalIntegral.integral_const_mul] at h₄
  rw [optimum,optimum,hg.csSup_eq,hg'.csSup_eq,Horizon.tail,
    ← intervalIntegral.integral_add_adjacent_intervals (hfp.intervalIntegrable 0 N)
      (hfp.intervalIntegrable N (N+3:ℕ))]
  linarith only [hi,h₂,h₃,h₄]

theorem clipping (hp : Horizon.Density p) (hm : AntitoneOn p (Ici 0))
    (hc : ConvexOn ℝ (Ici 0) p) (hd : 0 ≤ D) :
    Horizon.value p D = Horizon.value p (min D (3/2000)) := by
  have hk : 0 ≤ min D (3/2000) := le_min hd (by norm_num)
  have ht := (Horizon.vanishes hp).div_const 8
  rw [zero_div] at ht
  have h := (RecordLimit.converges hp hk).add ht
  rw [add_zero] at h
  have hi : Tendsto (fun n : ℕ => n+3) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 3) tendsto_id
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto ((RecordLimit.converges hp hd).comp hi) h
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact price hn hp hm hc hd
  · apply csSup_le (Horizon.nonempty hk p)
    rintro _ ⟨f,hf,rfl⟩
    refine Horizon.below hp (f:=f) ⟨hf.1,hf.2.1,fun i => ⟨?_,(hf.2.2 i).2⟩⟩
    exact (neg_le_neg (min_le_left _ _)).trans (hf.2.2 i).1

#print axioms finite_witness
#print axioms upper
#print axioms price
#print axioms clipping
end
end Periodic.TaperFull
