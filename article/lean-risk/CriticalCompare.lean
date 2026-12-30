import CriticalRoot
namespace Periodic.CriticalCompare
noncomputable section
open Real Set Filter Periodic.CriticalRate Periodic.CriticalStrict Periodic.CriticalRoot
set_option maxHeartbeats 1000000
variable {v w x z t : ℝ}

/-- Extra starting height covers every parameter discrepancy, with the
same additive slack maintained throughout the forward comparison. -/
theorem orbit (hw : 0 ≤ w) (h : w ≤ v) (hx : 4/5 ≤ x) (n : ℕ) :
    y w x n ≤ y v x n ∧
    y v x n + 5*(v-w)/8 ≤ y w (x+5*(v-w)/8) n := by
  have hv := hw.trans h
  have hd : 0 ≤ 5*(v-w)/8 := by linarith
  induction n with
  | zero => rw [init,init,init]; constructor <;> linarith
  | succ n ih =>
    have ha := CriticalRate.floor hw hx n
    have hb := CriticalRate.floor hv hx n
    have h1 := pow_le_pow_left₀ (by linarith) ih.1 2
    have h2 := pow_le_pow_left₀ (by linarith) ih.2 2
    have h3 := mul_le_mul_of_nonneg_right hb hd
    rw [CriticalRate.succ,CriticalRate.succ,CriticalRate.succ,f,f,f]
    constructor
    · linarith
    · nlinarith only [h2,h3,sq_nonneg (5*(v-w)/8)]

theorem rates (hw : 0 ≤ w) (h : w ≤ v) (hu : v ≤ 1/10) (hx : 4/5 ≤ x) :
    g w x ≤ g v x ∧ g v x ≤ g w (x+5*(v-w)/8) := by
  have hv := hw.trans h
  have hz : 4/5 ≤ x+5*(v-w)/8 := by linarith
  constructor
  · apply le_of_tendsto_of_tendsto (limit hw (h.trans hu) hx) (limit hv hu hx)
    filter_upwards with j
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact log_le_log (by linarith [CriticalRate.floor hw hx j])
      (div_le_div_of_nonneg_right (orbit hw h hx j).1 (by norm_num))
  · apply le_of_tendsto_of_tendsto (limit hv hu hx) (limit hw (h.trans hu) hz)
    filter_upwards with j
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact log_le_log (by linarith [CriticalRate.floor hv hx j])
      (by linarith [(orbit hw h hx j).2])

theorem inverse_bound (hw : 0 ≤ w) (h : w ≤ v) (hu : v ≤ 1/10)
    (hx : 4/5 ≤ x) (hz : 4/5 ≤ z) (he : g v x = g w z) :
    0 ≤ z-x ∧ z-x ≤ 5*(v-w)/8 := by
  obtain ⟨a,b⟩ := rates hw h hu hx
  have mon := strict hw (h.trans hu)
  constructor
  · by_contra! hel
    have ht := mon hz hx (by linarith)
    linarith
  · by_contra! hel
    have hl : 4/5 ≤ x+5*(v-w)/8 := by linarith
    have ht := mon hl hz (by linarith)
    linarith

theorem critical (hv : 0 ≤ v) (hu : v ≤ 1/10) (ht : 1 ≤ t) (ht' : t ≤ 2)
    (hx : 4/5 ≤ x) (he : g v x = t/4) :
    0 ≤ r t-x ∧ r t-x ≤ 5*v/8 := by
  obtain ⟨hl,_,hs⟩ := spec ht ht'
  simpa using inverse_bound le_rfl hv hu hx hl.le (he.trans hs.symm)

theorem continuous_root : ContinuousOn r (Icc 1 2) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  obtain ⟨a,_,b⟩ := spec ht.1 ht.2
  let δ := min ((r t-4/5)/2) (ε/2)
  have hd : 0 < δ := lt_min (by linarith) (by linarith)
  have hu : δ ≤ ε/2 := min_le_right _ _
  have hl : 4/5 ≤ r t-δ := by linarith [show δ ≤ (r t-4/5)/2 from min_le_left _ _]
  have hh : 4/5 ≤ r t+δ := by linarith
  have mon := strict (v := 0) le_rfl (by norm_num)
  have lo := mon hl a.le (by linarith)
  have hi := mon a.le hh (by linarith)
  refine ⟨min (t-4*g 0 (r t-δ)) (4*g 0 (r t+δ)-t), lt_min (by linarith) (by linarith),?_⟩
  intro u hu' heu
  obtain ⟨c,_,f⟩ := spec hu'.1 hu'.2
  rw [Real.dist_eq] at heu ⊢
  obtain ⟨p,q⟩ := abs_lt.mp heu
  have h1 := min_le_left (t-4*g 0 (r t-δ)) (4*g 0 (r t+δ)-t)
  have h2 := min_le_right (t-4*g 0 (r t-δ)) (4*g 0 (r t+δ)-t)
  rw [abs_lt]
  constructor
  · by_contra! h
    have gh := mon.monotoneOn c.le hl (by linarith)
    linarith
  · by_contra! h
    have gh := mon.monotoneOn hh c.le (by linarith)
    linarith

#print axioms orbit
#print axioms rates
#print axioms inverse_bound
#print axioms critical
#print axioms continuous_root
end
end Periodic.CriticalCompare
