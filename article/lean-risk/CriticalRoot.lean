import CriticalStrict
import CriticalPositive
namespace Periodic.CriticalRoot
noncomputable section
open Real Set Periodic.CriticalRate Periodic.CriticalStrict
set_option maxHeartbeats 1000000
variable {v t u : ℝ}

theorem low (hv : 0 ≤ v) (hv' : v ≤ 1/10) : g v (4/5) < 1/4 := by
  have a := (bounds hv hv' (le_refl (4/5)) 2).2
  have h1 : y v (4/5) 1 ≤ 217/100 := by
    rw [CriticalRate.succ, init, f]
    linarith
  have h2 : y v (4/5) 2 < 3 := by
    rw [CriticalRate.succ, f]
    nlinarith [pow_le_pow_left₀ (by linarith [CriticalRate.floor hv (le_refl (4/5)) 1]) h1 2]
  have h3 : exp (2^2*g v (4/5)) < exp 1 := by
    linarith [add_one_lt_exp (by norm_num : (1:ℝ) ≠ 0)]
  linarith [exp_lt_exp.mp h3]

theorem high (hv : 0 ≤ v) (hv' : v ≤ 1/10) : 1/2 < g v (23/10) := by
  have a := (bounds hv hv' (by norm_num : (4:ℝ)/5 ≤ 23/10) 1).1
  have he : exp 1 ≤ (8/7:ℝ)^8 := by
    have h := exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num)
    have hh := pow_le_pow_left₀ (exp_pos _).le h 8
    rw [← exp_nat_mul] at hh
    norm_num at hh ⊢
    exact hh
  rw [CriticalRate.succ, init, f] at a
  have h3 : exp 1 < exp (2^1*g v (23/10)) := by linarith
  linarith [exp_lt_exp.mp h3]

theorem unique (hv : 0 ≤ v) (hv' : v ≤ 1/10) (ht : 1 ≤ t) (ht' : t ≤ 2) :
    ∃! z, 4/5 < z ∧ z < 23/10 ∧ g v z = t/4 := by
  have h1 : g v (4/5) < t/4 := by linarith [low hv hv']
  have h2 : t/4 < g v (23/10) := by linarith [high hv hv']
  have hi := intermediate_value_Icc (by norm_num : (4:ℝ)/5 ≤ 23/10)
    ((continuity hv hv').mono Icc_subset_Ici_self)
  obtain ⟨z,hz,he⟩ := hi (show t/4 ∈ Icc _ _ from ⟨h1.le,h2.le⟩)
  have hz1 := hz.1.lt_of_ne (by intro e; rw [e,he] at h1; exact lt_irrefl _ h1)
  have hz2 := hz.2.lt_of_ne (by intro e; rw [← e,he] at h2; exact lt_irrefl _ h2)
  exact ⟨z,⟨hz1,hz2,he⟩,fun y hy =>
    (strict hv hv').injOn hy.1.le hz.1 (hy.2.2.trans he.symm)⟩

def r (t : ℝ) : ℝ := if h : 1 ≤ t ∧ t ≤ 2 then
  (unique (v := 0) le_rfl (by norm_num) h.1 h.2).exists.choose else 0

theorem spec (ht : 1 ≤ t) (ht' : t ≤ 2) :
    4/5 < r t ∧ r t < 23/10 ∧ g 0 (r t) = t/4 := by
  rw [r,dif_pos (And.intro ht ht')]
  exact (unique (v := 0) le_rfl (by norm_num) ht ht').exists.choose_spec

theorem order : StrictMonoOn r (Icc 1 2) := by
  intro t ht u hu h
  obtain ⟨a,_,b⟩ := spec ht.1 ht.2
  obtain ⟨c,_,d⟩ := spec hu.1 hu.2
  by_contra! hl
  have he := (strict (v := 0) le_rfl (by norm_num)).monotoneOn c.le a.le hl
  linarith

theorem rounded (ht : 1 ≤ t) (ht' : t ≤ 2) {d M P : ℕ}
    (hM : M = 32*((d+9)/2)) (hP : P = d+6*M.size+24) :
    CriticalChains.b (r t) M ≤ (CriticalPositive.units t P M:ℝ)/2^P ∧
    (CriticalPositive.units t P M:ℝ)/2^P ≤ CriticalChains.b (r t) M + 12*M*(1/(2:ℝ)^P) := by
  obtain ⟨a,b,h⟩ := spec ht ht'
  exact CriticalPositive.endpoint ht a.le (by linarith) h hM hP

#print axioms low
#print axioms high
#print axioms unique
#print axioms spec
#print axioms order
#print axioms rounded
end
end Periodic.CriticalRoot
