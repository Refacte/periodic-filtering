import RecordLimit

namespace Periodic.TaperLimit
noncomputable section
open Horizon Bowl MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 2000000
variable {p q f : ℝ → ℝ} {D : ℝ} {M N : ℕ}

/-- Compare on the whole half-line. The price sees only the missing mass. -/
theorem compare (hp : Density p) (hq : Continuous q) (hm : M ≤ N)
    (he : ∀ t ∈ Icc (0:ℝ) M, q t = p t)
    (hw : ∀ t ∈ Icc (M:ℝ) N, 0 ≤ q t ∧ q t ≤ p t)
    (hf : admissible D f) :
    -(D + 1/8) * tail p M ≤ target p f - (∫ t in (0:ℝ)..(N:ℝ), f t * q t) ∧
      target p f - (∫ t in (0:ℝ)..(N:ℝ), f t * q t) ≤ tail p M / 8 := by
  have hd : 0 ≤ D := by linarith [(hf.2.2 0).1,(hf.2.2 0).2]
  have hm' : (M:ℝ) ≤ N := by exact_mod_cast hm
  have hc := hf.1.continuous
  have hi := hp.finite.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg (α:=ℝ) N))
  have hj := hp.finite.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg (α:=ℝ) M))
  have hu := Horizon.finite hp hf
  have hv := hu.mono_set (Ioi_subset_Ioi (Nat.cast_nonneg (α:=ℝ) N))
  have e : (∫ t in (0:ℝ)..(M:ℝ), f t * p t) = ∫ t in (0:ℝ)..(M:ℝ), f t * q t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (Nat.cast_nonneg _)]
    intro t ht
    dsimp
    rw [he t ht]
  have a := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mul hp.cont).intervalIntegrable (μ := volume) (0:ℝ) M) ((hc.mul hp.cont).intervalIntegrable (μ := volume) M N)
  have b := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mul hq).intervalIntegrable (μ := volume) (0:ℝ) M) ((hc.mul hq).intervalIntegrable (μ := volume) M N)
  have bound (t : ℝ) (ht : t ∈ Icc (M:ℝ) N) :
      -(D+1/8)*p t ≤ f t*p t - f t*q t ∧ f t*p t - f t*q t ≤ (1/8)*p t := by
    have h := envelope hf ((Nat.cast_nonneg M).trans ht.1)
    obtain ⟨l,u⟩ := hw t ht
    rw [← mul_sub]
    constructor
    · apply le_trans _ (mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr u))
      nlinarith
    · exact (mul_le_mul_of_nonneg_right h.2 (sub_nonneg.mpr u)).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ l) (by norm_num))
  have cp := (hc.mul hp.cont).intervalIntegrable (μ := volume) (M:ℝ) N
  have cq := (hc.mul hq).intervalIntegrable (μ := volume) (M:ℝ) N
  have lo := intervalIntegral.integral_mono_on hm'
    ((hp.cont.intervalIntegrable (μ := volume) _ _).const_mul (-(D+1/8))) (cp.sub cq)
    (fun t ht => (bound t ht).1)
  have up := intervalIntegral.integral_mono_on hm' (cp.sub cq)
    ((hp.cont.intervalIntegrable (μ := volume) _ _).const_mul (1/8:ℝ)) (fun t ht => (bound t ht).2)
  rw [intervalIntegral.integral_sub cp cq,intervalIntegral.integral_const_mul] at lo up
  have tl := setIntegral_mono_on (hi.const_mul (-(D+1/8))) hv measurableSet_Ioi
    (fun t ht => mul_le_mul_of_nonneg_right
      (show -(D+1/8) ≤ f t from by
        linarith [(envelope hf ((Nat.cast_nonneg N).trans (le_of_lt ht))).1])
      (hp.pos t ((Nat.cast_nonneg N).trans_lt ht)).le)
  rw [integral_const_mul] at tl
  have tu := price hp hf N
  unfold tail at tu ⊢
  unfold target at tu ⊢
  rw [← intervalIntegral.integral_interval_add_Ioi hu hv,
    ← intervalIntegral.integral_interval_add_Ioi hj hi]
  dsimp only [Pi.mul_apply] at a b lo up
  exact ⟨by linarith only [lo,e,a,b,tl],by linarith only [up,e,a,b,tu,
    intervalIntegral.integral_interval_add_Ioi hu hv]⟩

theorem estimate (hp : Density p) (hq : Continuous q)
    (hpos : ∀ t ∈ Ioo (0:ℝ) N, 0 < q t) (hn : 1 ≤ N) (hm : M ≤ N)
    (he : ∀ t ∈ Icc (0:ℝ) M, q t = p t)
    (hw : ∀ t ∈ Icc (M:ℝ) N, 0 ≤ q t ∧ q t ≤ p t) (hd : 0 ≤ D) :
    -(tail p M / 8) ≤ FiniteDual.optimum q N D - value p D ∧
      FiniteDual.optimum q N D - value p D ≤ (min D (1/16)+1/8)*tail p M := by
  obtain ⟨_,f,_,_,hend,hz,hi,h⟩ := FiniteDual.strong hn hq hpos hd
  obtain ⟨_,_,maxD,_⟩ := h D (min_le_left _ _) le_rfl
  rw [FiniteDual.optimum,maxD.csSup_eq]
  constructor
  · rw [neg_le_sub_iff_le_add]
    apply csSup_le (Horizon.nonempty hd p)
    rintro _ ⟨u,hu,rfl⟩
    have a := (compare hp hq hm he hw hu).2
    have b := maxD.2 ⟨u,⟨hu.1,hu.2.1,fun j _ => hu.2.2 j⟩,rfl⟩
    linarith
  · obtain ⟨hf,ev,_,ev',_⟩ := h _ le_rfl (min_le_left _ _)
    have h0 : f ((↑(N-1:ℕ)):ℝ) = 0 := by
      apply le_antisymm (hz (N-1) (by omega)).2
      by_contra! hneg
      have b := (hi (N-1) (by omega) hneg).2.1
      omega
    obtain ⟨g,hg,hl,hb,hg',_⟩ := Extend.extend hn hf hend h0
    have hgD : admissible D g :=
      ⟨hg,hl,fun i => ⟨(neg_le_neg (min_le_left _ _)).trans (hb i).1,(hb i).2⟩⟩
    have a := (compare hp hq hm he hw (show admissible (min D (1/16)) g from ⟨hg,hl,hb⟩)).1
    have hfg : (∫ t in (0:ℝ)..(N:ℝ), g t * q t) = ∫ t in (0:ℝ)..(N:ℝ), f t * q t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (Nat.cast_nonneg _)]
      exact fun t ht => by dsimp; rw [hg' t ht]
    rw [hfg,ev,ev'] at a
    linarith only [a,below hp hgD]

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k : ℕ}

theorem error (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hd : 0 ≤ D) (hk : 1 ≤ k) :
    -(tail (Hat.profile s a l) (4*k)/8) ≤ FiniteDual.optimum (Hat.recent s a l k) (5*k) D -
      value (Hat.profile s a l) D ∧
    FiniteDual.optimum (Hat.recent s a l k) (5*k) D - value (Hat.profile s a l) D ≤
      (min D (1/16)+1/8)*tail (Hat.profile s a l) (4*k) := by
  obtain ⟨hc,_,hp⟩ := Cutoff.recent ha hl hn hk
  refine estimate (bank ha hl hn) hc hp (by omega) (by omega) ?_ ?_ hd
  · intro t ht
    have v := ht.2
    push_cast at v
    rw [Hat.recent,Taper.before (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr v) (by positivity)),
      sub_zero,one_mul]
  · intro t _
    have h := Taper.cut_mem ((t-4*k)/k)
    have h' := (Balance.strict ha hn t).le
    exact ⟨mul_nonneg (sub_nonneg.mpr h.2) h',mul_le_of_le_one_left h' (sub_le_self _ h.1)⟩

theorem converges (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hd : 0 ≤ D) :
    Tendsto (fun k : ℕ => FiniteDual.optimum (Hat.recent s a l k) (5*k) D)
      atTop (𝓝 (value (Hat.profile s a l) D)) := by
  have hm : Tendsto (fun k : ℕ => 4*k) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn'
    omega
  have ht : Tendsto (fun k : ℕ => tail (Hat.profile s a l) (4*k)) atTop (𝓝 0) :=
    (vanishes (bank ha hl hn)).comp hm
  have hc := tendsto_const_nhds (x := value (Hat.profile s a l) D) (f:=atTop (α:=ℕ))
  have u := hc.sub (ht.div_const 8)
  have v := hc.add (ht.const_mul (min D (1/16)+1/8))
  rw [zero_div,sub_zero] at u
  rw [mul_zero,add_zero] at v
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' u v
  · filter_upwards [eventually_ge_atTop 1] with n hn'
    linarith only [(error ha hl hn hd hn').1]
  · filter_upwards [eventually_ge_atTop 1] with n hn'
    linarith only [(error ha hl hn hd hn').2]

theorem transfer (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hd : 0 ≤ D) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k : ℕ, 1 ≤ k → FiniteDual.optimum (Hat.recent s a l k) (5*k) D =
      FiniteDual.optimum (Hat.recent s a l k) (5*k) (min D c)) :
    value (Hat.profile s a l) D = value (Hat.profile s a l) (min D c) := by
  apply tendsto_nhds_unique (converges ha hl hn hd)
  refine (converges ha hl hn (le_min hd hc)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (h k hk).symm

#print axioms compare
#print axioms estimate
#print axioms error
#print axioms converges
#print axioms transfer
end
end Periodic.TaperLimit
