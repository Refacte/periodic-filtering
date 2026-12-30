import PolyBase

namespace Periodic.PolyWindow
noncomputable section
open Setup Taper
set_option maxHeartbeats 1200000

theorem small_recip {x : ℝ} (hx : (m:ℝ) ≤ x) : 1/x ≤ α := by
  have hm : 0 < (m:ℝ) := by norm_num [m]
  exact (one_div_le_one_div_of_le hm hx).trans (by norm_num [m,α])

theorem flat {b : Bool} {k j : ℕ} (hk : m ≤ k) (hj : b = false ∨ j < 4*k) :
    Nonempty (Jet b k j) := by
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by unfold m at hk; omega)
  have hx (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      w b k (j+t) = 1 ∧ dw b k (j+t) = 0 := by
    rcases hj with rfl | ha
    · exact ⟨rfl,rfl⟩
    have h' : (j:ℝ)+1 ≤ 4*k := by exact_mod_cast (show j+1 ≤ 4*k by omega)
    have h : ((j:ℝ)+t-4*k)/k ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by linarith [ht.2]) hk0.le
    have hz : level (((j:ℝ)+t-4*k)/k) = 0 := by
      simp [level,max_eq_left h]
    cases b
    · exact ⟨rfl,rfl⟩
    · simp only [w,dw,if_true,before h,hz]
      norm_num
  have h0 := hx 0 ⟨by norm_num,by norm_num⟩
  rw [add_zero] at h0
  have h1 := hx 1 ⟨by norm_num,le_rfl⟩
  have hw : wt b k j = 1 := h0.1
  have hu : u b k j = 1 / (k:ℝ) := by
    rcases hj with rfl | ha
    · rfl
    have e : min k (5*k-j) = k := by omega
    simp [u,e]
  refine ⟨⟨fun _ => 1,fun _ => 0,fun _ => 0,?_,fun t ht => (hx t ht).1.symm,
    h0.2.symm,h1.2.symm,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact ⟨continuous_const,continuous_const,fun t _ => hasDerivAt_const t (1:ℝ),
      fun t _ => hasDerivAt_const t (0:ℝ)⟩
  · rw [hw]; norm_num
  · rw [hu]; positivity
  · rw [hu]; exact small_recip (by exact_mod_cast hk)
  · rw [hw,hu,h0.2,abs_zero]; positivity
  · intro _ _; norm_num [hw]
  · intro _ _; rw [hw,hu,abs_zero]; positivity
  · intro _ _; rw [hw,hu,abs_zero]; positivity

theorem reflect_point {x d K : ℝ} (hk : 0 < K) (hd : 0 ≤ d) (hu : d ≤ K)
    (he : d = 5*K-x) :
    1-cut ((x-4*K)/K) = shape (d/K) ∧
    d1 (level ((x-4*K)/K)) K = d1 (d/K) K := by
  have e : (x-4*K)/K = 1-d/K := by field_simp; linarith
  have hn : 0 ≤ d/K := by positivity
  have hm := (div_le_one hk).mpr hu
  rw [Variance.reflect,e,sub_sub_cancel]
  have f (y : ℝ) (ha : 0 ≤ y) (hb : y ≤ 1) : level y = y := by
    simp only [level,max_eq_right ha,min_eq_right hb]
  constructor
  · rw [cut,f _ hn hm]
  · rw [f _ (by linarith) (by linarith)]
    unfold d1
    rw [sub_sub_cancel]
    ring

theorem transition {k j : ℕ} (hk : m ≤ k) (hj : 4*k ≤ j) (hr : j+m < 5*k) :
    Nonempty (Jet true k j) := by
  let K : ℝ := k
  let d : ℝ := 5*K-j
  have hK : 0 < K := by unfold K; exact_mod_cast (show 0 < k by unfold m at hk; omega)
  have hl : (m:ℝ) < d := by
    have h : (j:ℝ)+m < 5*K := by unfold K; exact_mod_cast hr
    unfold d; linarith
  have h1 : 1 ≤ d := le_trans (by norm_num [m]) hl.le
  have hd : 0 < d := by linarith
  have hu : d ≤ K := by
    have h : 4*K ≤ (j:ℝ) := by unfold K; exact_mod_cast hj
    unfold d; linarith
  have hr' : u true k j = 1/d := by
    have e : min k (5*k-j) = 5*k-j := by omega
    simp only [u,if_true,e,Nat.cast_sub (show j ≤ 5*k by omega),Nat.cast_mul,Nat.cast_ofNat]
    rfl
  have coord (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      (d-t)/K ∈ Set.Icc (0:ℝ) (d/K) := by
    exact ⟨div_nonneg (by linarith [ht.2]) hK.le,
      div_le_div_of_nonneg_right (sub_le_self _ ht.1) hK.le⟩
  have hx (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      w true k (j+t) = shape ((d-t)/K) ∧
      dw true k (j+t) = d1 ((d-t)/K) K :=
    reflect_point hK (by linarith [ht.2] : 0 ≤ d-t) (by linarith [ht.1] : d-t ≤ K)
      (by unfold d; ring : d-t = 5*K-((j:ℝ)+t))
  have h0 := hx 0 ⟨le_rfl,by norm_num⟩
  rw [add_zero,sub_zero] at h0
  have hω : wt true k j = shape (d/K) := h0.1
  refine ⟨⟨_,_,_,smooth d K,fun t ht => (hx t ht).1.symm,?_,
    (hx 1 ⟨by norm_num,le_rfl⟩).2.symm,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [sub_zero,h0.2]
  · rw [hω]; exact positive (by positivity) ((div_le_one hK).mpr hu)
  · rw [hr']; positivity
  · rw [hr']; exact small_recip hl.le
  · rw [hω,hr',h0.2]
    exact left_bound hd hK hu
  · intro t ht
    rw [← (hx t ht).1, abs_of_nonneg (mem _ _ _).1]
    exact decreasing true k (le_add_of_nonneg_right ht.1)
  · intro t ht
    rw [hω,hr']
    exact first_bound hd hK hu (coord t ht)
  · intro t ht
    rw [hω,hr']
    exact second_bound hd hK hu (coord t ht)

/-- Uniform derivative envelope for the actual full and prefix windows.
Each derivative at a knot is independent of the incident cell. -/
theorem jet {b : Bool} {k j : ℕ} (hk : m ≤ k) (hj : reg b k j) :
    Nonempty (Jet b k j) := by
  by_cases h : b = false ∨ j < 4*k
  · exact flat hk h
  have hb : b = true := by cases b <;> simp_all
  subst b
  exact transition hk (by omega) (hj.resolve_left (by decide))

#print axioms small_recip
#print axioms flat
#print axioms reflect_point
#print axioms transition
#print axioms jet
end
end Periodic.PolyWindow
