import BulkSpec
import PolySpec

namespace Periodic.Bulk
noncomputable section
open Setup
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {b : Bool} {k j : ℕ}
set_option maxHeartbeats 1200000

def pole (a l j t : ℝ) := a * Real.exp (-(l*(j+t)))
def level (a l j : ℝ) (W : ℝ → ℝ) (t : ℝ) :=
  W t * pole a l j t
def rate (a l j : ℝ) (W D : ℝ → ℝ) (t : ℝ) :=
  (D t - W t*l) * pole a l j t
def curve (a l j : ℝ) (W D Q : ℝ → ℝ) (t : ℝ) :=
  (Q t - 2*D t*l + W t*l^2) * pole a l j t

theorem d_pole (a l j t : ℝ) : HasDerivAt (pole a l j) (-(l*pole a l j t)) t := by
  have d := (((((hasDerivAt_id' t).const_add j).const_mul l).neg).exp).const_mul a
  convert d using 1
  simp only [pole,Pi.neg_apply]
  ring

theorem pole_cell (a l j : ℝ) {W D Q : ℝ → ℝ} (hw : Local.Cell W D Q) :
    Local.Cell (level a l j W) (rate a l j W D) (curve a l j W D Q) := by
  have hp : Continuous (pole a l j) :=
    continuous_iff_continuousAt.mpr fun t => (d_pole a l j t).continuousAt
  refine ⟨hw.cont.mul hp, (hw.slope.sub (hw.cont.mul continuous_const)).mul hp, ?_, ?_⟩
  · intro t ht
    have e := (hw.first t ht).mul (d_pole a l j t)
    convert e using 1
    unfold rate
    ring
  · intro t ht
    have e := ((hw.second t ht).sub ((hw.first t ht).mul_const l)).mul (d_pole a l j t)
    convert e using 1
    simp only [curve,Pi.sub_apply]
    ring

def sum (s : Finset ι) (f : ι → ℝ → ℝ) (t : ℝ) := ∑ i ∈ s, f i t

theorem sum_cell {W D Q : ι → ℝ → ℝ} (h : ∀ i ∈ s, Local.Cell (W i) (D i) (Q i)) :
    Local.Cell (sum s W) (sum s D) (sum s Q) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact continuous_finset_sum s (fun i hi => (h i hi).cont)
  · exact continuous_finset_sum s (fun i hi => (h i hi).slope)
  · intro t ht
    exact HasDerivAt.fun_sum fun i hi => (h i hi).first t ht
  · intro t ht
    exact HasDerivAt.fun_sum fun i hi => (h i hi).second t ht

theorem pole_bound {a l t : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hw : PolyWindow.Jet b k j) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |curve a l j hw.W hw.D hw.Q t| ≤
    420*wt b k j * Taper.pure a l j * (l + u b k j)^2 := by
  have hp : 0 ≤ pole a l j t := mul_nonneg ha (Real.exp_nonneg _)
  have hr : pole a l j t ≤ Taper.pure a l j :=
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht.1) hl.le))) ha
  have hd : |2*hw.D t*l| ≤ 2*(140*wt b k j*u b k j)*l := by
    rw [abs_mul,abs_mul,abs_of_pos hl,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw.first t ht) (by norm_num)) hl.le
  have he : |hw.W t*l^2| ≤ wt b k j*l^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg l)]
    exact mul_le_mul_of_nonneg_right (hw.zeroth t ht) (sq_nonneg _)
  have hc : |hw.Q t - 2*hw.D t*l + hw.W t*l^2| ≤ 420*wt b k j*(l + u b k j)^2 := by
    have eq := (abs_add_le (hw.Q t - 2*hw.D t*l) (hw.W t*l^2)).trans
      (add_le_add ((abs_sub (hw.Q t) (2*hw.D t*l)).trans (add_le_add (hw.second t ht) hd)) he)
    have a1 := mul_nonneg (mul_nonneg hw.pos.le hw.nn) hl.le
    have a2 := mul_nonneg hw.pos.le (sq_nonneg l)
    linarith only [eq,a1,a2]
  unfold curve
  rw [abs_mul,abs_of_nonneg hp]
  exact (mul_le_mul hc hr hp ((abs_nonneg _).trans hc)).trans_eq (by ring)

theorem q_sum (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hw : PolyWindow.Jet b k j) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    |sum s (fun i => curve (a i) (l i) j hw.W hw.D hw.Q) t| ≤ 512*T s a l b k j := by
  have e : |sum s (fun i => curve (a i) (l i) j hw.W hw.D hw.Q) t| ≤ 420*T s a l b k j := by
    unfold sum T Variance.T
    rw [← mul_assoc,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro i hi
    exact (pole_bound (ha i hi) (hl i hi) hw ⟨ht.1.le,ht.2.le⟩).trans_eq (by ring)
  linarith only [e,abs_nonneg (sum s (fun i => curve (a i) (l i) j hw.W hw.D hw.Q) t)]

def weight (a l : ℝ) (b : Bool) (k j : ℕ) : ℝ := wt b k j * Taper.pure a l j
def speed (l : ℝ) (b : Bool) (k j : ℕ) : ℝ := dw b k j / wt b k j - l

theorem sum_weight (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k j : ℕ) :
    (∑ i ∈ s, weight (a i) (l i) b k j) = A s a l b k j := by
  unfold A prof Hat.profile weight
  rw [Finset.mul_sum]
  rfl

theorem sum_speed (s : Finset ι) (a l : ι → ℝ) (hw : PolyWindow.Jet b k j) :
    (∑ i ∈ s, weight (a i) (l i) b k j * speed (l i) b k j) = DA s a l b k j := by
  unfold weight speed DA Taper.pure
  apply Finset.sum_congr rfl
  intro i _
  change _ = (dw b k j - wt b k j*l i) * _
  have h := hw.pos.ne'
  field_simp

theorem speed_bound {l : ℝ} (hw : PolyWindow.Jet b k j) (hl : 0 < l) :
    |speed l b k j| ≤ 4 * u b k j + l := by
  have h : |dw b k j / wt b k j| ≤ 4*u b k j := by
    rw [abs_div,abs_of_pos hw.pos,div_le_iff₀ hw.pos]
    exact hw.slope.trans_eq (by ring)
  exact (abs_sub _ _).trans (add_le_add h (abs_of_pos hl).le)

theorem weight_nn {a l : ℝ} (ha : 0 ≤ a) (hw : PolyWindow.Jet b k j) :
    0 ≤ weight a l b k j :=
  mul_nonneg hw.pos.le (mul_nonneg ha (Real.exp_nonneg _))

theorem square_bound (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hw : PolyWindow.Jet b k j) (hp : 0 < A s a l b k j) :
    A s a l b k j * (v s a l b k j)^2 ≤ 16*T s a l b k j := by
  have h := Variance.variance s (fun i => weight (a i) (l i) b k j)
     (fun i => speed (l i) b k j) (fun i hi => weight_nn (ha i hi) hw)
  rw [sum_weight,sum_speed s a l hw] at h
  have he : A s a l b k j * (v s a l b k j)^2 =
      (DA s a l b k j)^2 / A s a l b k j := by
    unfold v
    field_simp
  rw [he]
  apply h.trans
  unfold T Variance.T
  rw [← mul_assoc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h₁ : (speed (l i) b k j)^2 ≤ (4*(l i + u b k j))^2 := by
    apply sq_le_sq.mpr
    exact (speed_bound hw (hl i hi)).trans ((by linarith [hl i hi] :
      4*u b k j+l i ≤ 4*(l i + u b k j)).trans (le_abs_self _))
  exact (mul_le_mul_of_nonneg_left h₁ (weight_nn (l:=l i) (ha i hi) hw)).trans_eq
    (by unfold weight; ring)

theorem velocity (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hu : ∀ i ∈ s, l i ≤ α) (hw : PolyWindow.Jet b k j)
    (hp : 0 < A s a l b k j) :
    |v s a l b k j| ≤ 5*α := by
  rw [v,abs_div,abs_of_pos hp,div_le_iff₀ hp,← sum_speed s a l hw,
    ← sum_weight,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have h := weight_nn (l:=l i) (ha i hi) hw
  rw [abs_mul,abs_of_nonneg h,mul_comm]
  exact mul_le_mul_of_nonneg_right
    ((speed_bound hw (hl i hi)).trans (by linarith [hw.small,hu i hi])) h

theorem temperature (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hu : ∀ i ∈ s, l i ≤ α) (hw : PolyWindow.Jet b k j) :
    512*T s a l b k j ≤ A s a l b k j / 131072 := by
  unfold T Variance.T A prof Hat.profile
  rw [← mul_assoc,Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_le_sum ?_
  intro i hi
  have h : (l i + u b k j)^2 ≤ (2*α)^2 :=
    pow_le_pow_left₀ (add_nonneg (hl i hi).le hw.nn) (by linarith [hu i hi,hw.small]) 2
  have h' : 512*(l i + u b k j)^2 ≤ 1/131072 := by
    apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 512)).trans
    norm_num [α]
  have e := mul_le_mul_of_nonneg_left h' (weight_nn (l:=l i) (ha i hi) hw)
  unfold weight Taper.pure wt at e
  unfold Taper.pure wt
  linarith only [e]

/-- A regular cell of the weighted slow subbank. All constants refer to
the actual finite positive bank. This step requires no pole separation. -/
theorem regular (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hu : ∀ i ∈ s, l i ≤ α) (hw : PolyWindow.Jet b k j)
    (hp : 0 < A s a l b k j) : Nonempty (Jet s a l b k j) := by
  refine ⟨⟨sum s (fun i => level (a i) (l i) j hw.W),
    sum s (fun i => rate (a i) (l i) j hw.W hw.D),
    sum s (fun i => curve (a i) (l i) j hw.W hw.D hw.Q),
    sum_cell (fun i _ => pole_cell (a i) (l i) j hw.cell),?_,?_,?_,
    q_sum ha hl hw,?_,?_,temperature ha hl hu hw⟩⟩
  · intro t ht
    simp only [sum, level, pole, prof, Hat.profile, hw.values t ht, Finset.mul_sum]
  · simp only [sum, rate, pole, hw.left, hw.values 0 ⟨le_rfl,by norm_num⟩, add_zero, DA]
  · simp only [sum, rate, pole, hw.right, hw.values 1 ⟨by norm_num,le_rfl⟩, DA]
  · exact (velocity ha hl hu hw hp).trans (by norm_num [α])
  · have q := square_bound ha hl hw hp
    linarith only [q,mul_nonneg hp.le (sq_nonneg (v s a l b k j))]

#print axioms d_pole
#print axioms pole_cell
#print axioms sum_cell
#print axioms pole_bound
#print axioms q_sum
#print axioms sum_weight
#print axioms sum_speed
#print axioms speed_bound
#print axioms weight_nn
#print axioms square_bound
#print axioms velocity
#print axioms temperature
#print axioms regular
end
end Periodic.Bulk
