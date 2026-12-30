import UniPoint
namespace Periodic.UniCell
noncomputable section
open Grid Physical Set KernelLimit UniPoint
set_option maxHeartbeats 2000000
variable {p : ℝ → ℝ} {x y z : Path} {D : ℝ}

def avg (x y : Path) : Path := fun i => (x i+y i)/2

def val (p : ℝ → ℝ) (i : ℕ) (x : Path) :=
  kernel (cells p i) (x i) (x (i+1))

theorem cval (h : Regular p) (i : ℕ) (x : Path) : Continuous (val p i x) :=
  (ShapeCore.cell (FiniteDual.continuous_cells h.cont (i+1) i (by omega)) _ _).cont

theorem formula (p : ℝ → ℝ) (i : ℕ) (x y : Path) :
    Link.integral p i ((avg x y) i) ((avg x y) (i+1)) =
      (∫ t in (0:ℝ)..1, |val p i x t + val p i y t|)/2 := by
  rw [← intervalIntegral.integral_div]
  unfold Link.integral
  congr 1
  ext t
  change |val p i (avg x y) t| = _
  rw [show val p i (avg x y) t = (val p i x t + val p i y t)/2 from by
    unfold val avg kernel; ring]
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]

theorem added (h : Regular p) (i : ℕ) (x y : Path) :
    Link.integral p i (x i) (x (i+1)) + Link.integral p i (y i) (y (i+1)) =
      ∫ t in (0:ℝ)..1, |val p i x t| + |val p i y t| :=
  (intervalIntegral.integral_add ((cval h i x).abs.intervalIntegrable _ _)
    ((cval h i y).abs.intervalIntegrable _ _)).symm

theorem cell_le (h : Regular p) (i : ℕ) (x y : Path) :
    Link.integral p i ((avg x y) i) ((avg x y) (i+1)) ≤
      (Link.integral p i (x i) (x (i+1)) + Link.integral p i (y i) (y (i+1)))/2 := by
  rw [formula,added h]
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on zero_le_one
    (((cval h i x).add (cval h i y)).abs.intervalIntegrable _ _)
    (((cval h i x).abs.add (cval h i y).abs).intervalIntegrable _ _)
    (fun _ _ => abs_add_le _ _)) (by norm_num)

theorem triangle (h : Regular p) (i : ℕ) (x y : Path)
    (he : (Link.integral p i (x i) (x (i+1)) + Link.integral p i (y i) (y (i+1)))/2 ≤
      Link.integral p i ((avg x y) i) ((avg x y) (i+1))) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |val p i x t + val p i y t| = |val p i x t| + |val p i y t| := by
  rw [formula,added h] at he
  by_contra hf
  have hc := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one ((cval h i x).add (cval h i y)).abs.continuousOn
    ((cval h i x).abs.add (cval h i y).abs).continuousOn
    (fun _ _ => abs_add_le _ _) ⟨t,ht,lt_of_le_of_ne (abs_add_le _ _) hf⟩
  exact (div_lt_div_of_pos_right hc (by norm_num : (0:ℝ)<2)).not_ge he

/-- A shared root of the two kernels is obtained by applying the intermediate
value theorem to their sum. The right ordinate follows from the left one. -/
theorem step (h : Regular p) (g : Limit p x z) (i : ℕ) (hx : x i = y i)
    (he : ∀ t ∈ Icc (0:ℝ) 1,
      |val p i x t + val p i y t| = |val p i x t| + |val p i y t|) :
    x (i+1) = y (i+1) := by
  let f := val p i x
  let q := val p i y
  have hc := (cval h i x).add (cval h i y)
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      0 ≤ f t ∧ 0 ≤ q t ∨ f t ≤ 0 ∧ q t ≤ 0 :=
    (abs_add_eq_add_abs_iff _ _).mp (he t ht)
  obtain ⟨a,ha,hf⟩ := low h g i
  have hf' : f a < 0 := hf
  have hn : f a + q a < 0 := by
    rcases hs a (Ioo_subset_Icc_self ha) with w | w <;> linarith
  have hex : ∃ t ∈ Ioo (0:ℝ) 1, f t+q t = 0 := by
    rcases high h g i with w|w
    · have h₀ : 0 < f 0 := w.trans_eq (values _ _ _).1.symm
      have hp : 0 < f 0 + q 0 := by
        rcases hs 0 ⟨le_rfl,zero_le_one⟩ with v | v <;> linarith
      obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo' ha.1.le hc.continuousOn
        (show (0:ℝ) ∈ Ioo (f a + q a) (f 0 + q 0) from ⟨hn,hp⟩)
      exact ⟨t,⟨ht.1,ht.2.trans ha.2⟩,ht'⟩
    · have h₀ : 0 < f 1 := w.trans_eq (values _ _ _).2.symm
      have hp : 0 < f 1 + q 1 := by
        rcases hs 1 ⟨zero_le_one,le_rfl⟩ with v | v <;> linarith
      obtain ⟨t,ht,ht'⟩ := intermediate_value_Ioo ha.2.le hc.continuousOn
        (show (0:ℝ) ∈ Ioo (f a + q a) (f 1 + q 1) from ⟨hn,hp⟩)
      exact ⟨t,⟨ha.1.trans ht.1,ht.2⟩,ht'⟩
  obtain ⟨t,ht,eq⟩ := hex
  have same : f t = q t := by
    rcases hs t (Ioo_subset_Icc_self ht) with w|w <;> linarith
  unfold f q val kernel at same
  rw [hx] at same
  exact mul_right_cancel₀ ht.1.ne' (by linarith only [same])

theorem charge (hD : 0 ≤ D) (p : ℝ → ℝ) (x y : Path) (i : ℕ) :
    penalty (raw p D) (avg x y) i ≤
    (penalty (raw p D) x i + penalty (raw p D) y i)/2 := by
  change D * Risk.loss (Moments.weights (Hat.hat p) (avg x y) i) ≤
    (D * Risk.loss (Moments.weights (Hat.hat p) x i) +
    D * Risk.loss (Moments.weights (Hat.hat p) y i))/2
  rw [← mul_add,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [show Moments.weights (Hat.hat p) (avg x y) i =
    (Moments.weights (Hat.hat p) x i + Moments.weights (Hat.hat p) y i)/2 from by
       unfold Moments.weights avg; ring]
  generalize Moments.weights (Hat.hat p) x i = a
  generalize Moments.weights (Hat.hat p) y i = b
  unfold Risk.loss
  apply max_le <;> linarith [le_max_left (-a) 0,le_max_left (-b) 0,
    le_max_right (-a) 0,le_max_right (-b) 0]

theorem lower (h : Regular p) (hD : 0 ≤ D) (hx : Infimum.full x) :
    Objective.optimum p Infimum.full D ≤ Objective.J p x D := by
  unfold Objective.optimum
  refine csInf_le ?_ ⟨x,hx,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  rw [← price h D hw.1]
  exact tsum_nonneg (KernelLimit.positive hD p w)

theorem unique (h : Regular p) (hD : 0 ≤ D) (g : Limit p x z)
    (hx : Infimum.full x) (hy : Infimum.full y)
    (hx' : Objective.J p x D = Objective.optimum p Infimum.full D)
    (hy' : Objective.J p y D = Objective.optimum p Infimum.full D) : x = y := by
  let d := raw p D
  have hu : Infimum.full (avg x y) :=
    ⟨(hx.1.add hy.1).div_const 2,by simp [avg,hx.2,hy.2]⟩
  have hm := lower h hD hu
  rw [← price h D hu.1] at hm
  rw [← price h D hx.1] at hx'
  rw [← price h D hy.1] at hy'
  have he : row d (avg x y) ≤ fun i => (row d x i + row d y i)/2 := by
    intro i
    simp only [row,d,raw]
    have b := charge hD p x y i
    simp only [raw] at b
    linarith only [cell_le h i x y,b]
  have eq (i : ℕ) : (row d x i + row d y i)/2 ≤ row d (avg x y) i := by
    by_contra! bad
    have q := Summable.tsum_lt_tsum he bad (rows h D hu.1)
      (((rows h D hx.1).add (rows h D hy.1)).div_const 2)
    rw [tsum_div_const,(rows h D hx.1).tsum_add (rows h D hy.1)] at q
    unfold Grid.cost at hx' hy' hm
    unfold d at q
    linarith only [hx',hy',hm,q]
  ext i
  induction i with
  | zero => exact hx.2.trans hy.2.symm
  | succ i ih =>
    apply step h g i ih
    apply triangle h
    have a := eq i
    have b := charge hD p x y i
    simp only [row,d,raw] at a b
    linarith only [a,b]

#print axioms cval
#print axioms formula
#print axioms added
#print axioms cell_le
#print axioms triangle
#print axioms step
#print axioms charge
#print axioms lower
#print axioms unique
end
end Periodic.UniCell
