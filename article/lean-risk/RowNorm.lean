import RowImage
import RowEnds
namespace Periodic.RowNorm
open Set MeasureTheory RowWave RowImage RowChain RowRoot RowEnds
noncomputable section
set_option maxHeartbeats 2600000
variable {a b K x y : ℝ} {n : ℕ} {f : ℝ → ℝ}

def bounded (K : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ K) ∧ IntervalIntegrable f volume 0 1 ∧
    IntervalIntegrable (fun t => t*f t) volume 0 1

/-- Incoming moments are q j. For a fixed start the additional first
cell has only its right moment prescribed. -/
def repair (n : ℕ) (K b : ℝ) : Prop :=
  ∀ r : ℕ → ℝ, (∀ j ≤ n, |r j| ≤ 1) →
    ∃ (q : ℕ → ℝ) (g : ℕ → ℝ → ℝ), |q 0| ≤ K*b ∧
      ∀ j ≤ n, bounded K (g j) ∧ first (g j)+q j = r j ∧ right (g j) = q (j+1)

theorem scale (h : bounded K f) (p : 0 ≤ a) :
    bounded (a*K) (fun t => a*f t) ∧ first (fun t => a*f t) = a*first f ∧
      right (fun t => a*f t) = a*right f := by
  have e (t u : ℝ) : u*(a*f t) = a*(u*f t) := by ring
  refine ⟨⟨?_,h.2.1.const_mul _,?_⟩,?_,?_⟩
  · intro t ht
    rw [abs_mul,abs_of_nonneg p]
    exact mul_le_mul_of_nonneg_left (h.1 t ht) p
  · simp only [e]
    exact h.2.2.const_mul _
  · simp only [first,e,intervalIntegral.integral_const_mul]
  simp only [right,e,intervalIntegral.integral_const_mul]

theorem initial (hk : 0 < K) (hx : |x| ≤ K*(1/2)) :
    ∃ f, bounded K f ∧ right f = x := by
  have t : |K⁻¹*x| ≤ 1/2 := by
    rw [abs_mul,abs_inv,abs_of_pos hk]
    exact (inv_mul_le_iff₀ hk).mpr hx
  obtain ⟨f,h,_,e⟩ := image.mp (RowLens.same t)
  obtain ⟨v,_,w⟩ := scale (K:=1) (f:=f) h hk.le
  rw [mul_one] at v
  exact ⟨_,v,by rw [w,e,mul_inv_cancel_left₀ hk.ne']⟩

theorem normalized (hk : 0 < K) : repair n K b ↔ box n K⁻¹ b := by
  constructor
  · intro h r hr
    obtain ⟨q,g,hq,hg⟩ := h (fun j => K*r j) (fun j hj => by
      rw [abs_mul,abs_of_pos hk]
      exact (mul_le_mul_of_nonneg_left (hr j hj) hk.le).trans (mul_inv_cancel₀ hk.ne').le)
    refine ⟨fun j => K⁻¹*q j,?_,?_⟩
    · rw [abs_mul,abs_inv,abs_of_pos hk]
      exact (inv_mul_le_iff₀ hk).mpr hq
    intro j hj
    obtain ⟨d,e,f⟩ := hg j hj
    obtain ⟨p,u,v⟩ := scale d (inv_pos.mpr hk).le
    rw [inv_mul_cancel₀ hk.ne'] at p
    refine image.mpr ⟨_,p,?_,by rw [v,f]⟩
    rw [u,show first (g j) = K*r j-q j by linarith only [e],mul_sub,
      inv_mul_cancel_left₀ hk.ne']
  intro h r hr
  obtain ⟨q,hq,hg⟩ := h (fun j => K⁻¹*r j) (fun j hj => by
    rw [abs_mul,abs_inv,abs_of_pos hk]
    exact (mul_le_mul_of_nonneg_left (hr j hj) (inv_pos.mpr hk).le).trans (mul_one _).le)
  have ex : ∀ j ≤ n, ∃ f, good f ∧ first f = K⁻¹*r j-q j ∧ right f = q (j+1) :=
    fun j h => image.mp (hg j h)
  choose! g H using ex
  refine ⟨fun j => K*q j,fun j t => K*g j t,?_,?_⟩
  · rw [abs_mul,abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left hq hk.le
  intro j hj
  obtain ⟨d,e,f⟩ := H j hj
  obtain ⟨p,u,v⟩ := scale (K:=1) (f:=g j) d hk.le
  rw [mul_one] at p
  refine ⟨p,?_,by rw [v,f]⟩
  rw [u,e,mul_sub,mul_inv_cancel_left₀ hk.ne',sub_add_cancel]

theorem raise (hb : 0 ≤ b) (hk : K ≤ x) (h : repair n K b) : repair n x b := by
  intro r hr
  obtain ⟨q,g,hq,hg⟩ := h r hr
  refine ⟨q,g,hq.trans (mul_le_mul_of_nonneg_right hk hb),?_⟩
  intro j hj
  obtain ⟨p,m⟩ := hg j hj
  exact ⟨⟨fun t ht => (p.1 t ht).trans hk,p.2⟩,m⟩

theorem finite (hb : 0 ≤ b) (hx : 0 < x) (h : critical n b x) :
    repair n K b ↔ 1/x ≤ K := by
  by_cases hk : 0 < K
  · rw [normalized hk,sharp hb h,one_div]
    exact inv_le_comm₀ hk hx
  constructor
  · intro p
    have m : 0 < (x+1)⁻¹ := by positivity
    have v := (sharp hb h).mp ((normalized m).mp
      (raise hb ((le_of_not_gt hk).trans m.le) p))
    rw [inv_inv] at v
    linarith
  intro k
  exact (hk ((show 0 < 1/x by positivity).trans_le k)).elim

theorem free_cost : (∀ n, repair n K 0) ↔ 1+Real.sqrt 2 ≤ K := by
  have p : 0 < K ∨ K ≤ 0 := lt_or_ge 0 K
  have z : free⁻¹ = 1+Real.sqrt 2 := by
    apply mul_left_cancel₀ base.1.ne'
    rw [mul_inv_cancel₀ base.1.ne']
    unfold free
    linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rcases p with hk|hk
  · simp only [normalized hk,free_all,← z]
    exact inv_le_comm₀ hk base.1
  constructor
  · intro h
    obtain ⟨x,hx,e,_⟩ := free_root 0
    have w := (finite le_rfl (base.1.trans_le hx) e).mp (h 0)
    exact ((not_lt_of_ge hk) ((one_div_pos.mpr (base.1.trans_le hx)).trans_le w)).elim
  intro h
  exact ((not_lt_of_ge hk) ((show 0 < 1+Real.sqrt 2 by positivity).trans_le h)).elim

theorem fixed_cost : (∀ n, repair n K (1/2)) ↔ 2 ≤ K := by
  by_cases hk : 0 < K
  · simp only [normalized hk,fixed_all]
    rw [one_div]
    exact inv_le_inv₀ hk (by norm_num : (0:ℝ) < 2)
  constructor
  · intro h
    obtain ⟨x,hx,e,_⟩ := fixed_root 0
    have w := (finite (by norm_num) (by linarith : 0 < x) e).mp (h 0)
    exact (hk ((one_div_pos.mpr (by linarith : 0 < x)).trans_le w)).elim
  intro h
  exact (hk (by linarith)).elim

#print axioms scale
#print axioms initial
#print axioms normalized
#print axioms raise
#print axioms finite
#print axioms free_cost
#print axioms fixed_cost
end
end Periodic.RowNorm
