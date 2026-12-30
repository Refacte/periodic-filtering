import Shape
namespace Periodic.Curvature
noncomputable section
open Set Physical Frame ShapeGeo
set_option maxHeartbeats 1600000
variable {p q : ℝ → ℝ} {x y z a b c : ℝ}

theorem rootL (hp : Continuous p) (hp' : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    (hx : 0 < x) (hy : y < 0) (ha : a ∈ Ioo (0:ℝ) 1)
    (ea : right p x y = -1/2 + a^2) : kernel p x y a = 0 := by
  let K := kernel p x y
  have h := ShapeCore.cell hp x y
  have hx' : 0 < K 0 := hx.trans_eq (values p x y).1.symm
  have hy' : K 1 < 0 := (values p x y).2.trans_lt hy
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo' zero_le_one h.cont.continuousOn
    (show (0:ℝ) ∈ Ioo (K 1) (K 0) from ⟨hy',hx'⟩)
  have l (t : ℝ) (ht : t ∈ Ioo (0:ℝ) u) : sg (K t) = 1 := by
    apply if_neg
    intro ht'
    exact he.not_lt (middle h hp' ht.1.le le_rfl ht'.le hy'.le u ⟨ht.2,hu.2⟩)
  have r (t : ℝ) (ht : t ∈ Ioo u 1) : sg (K t) = -1 :=
    if_pos (middle h hp' hu.1.le le_rfl he.le hy'.le t ht)
  have v := ShapeInt.switch h.cont hu 1 (-1) l r 0 1
  rw [ShapeInt.two] at v
  have w : right p x y = -1/2 + u^2 := v.trans (by ring)
  have au : a = u := by nlinarith only [ea,w,ha.1,hu.1]
  rw [au]
  exact he

theorem rootR (hq : Continuous q) (hq' : ∀ t ∈ Ioo (0:ℝ) 1, 0 < q t)
    (hy : y < 0) (hz : 0 < z) (hb : b ∈ Ioo (0:ℝ) 1)
    (eb : left q y z = -1/2 + b^2) : kernel q y z (1-b) = 0 := by
  let K := kernel q y z
  have h := ShapeCore.cell hq y z
  have hy' : K 0 < 0 := (values q y z).1.trans_lt hy
  have hz' : 0 < K 1 := hz.trans_eq (values q y z).2.symm
  obtain ⟨u,hu,he⟩ := intermediate_value_Ioo zero_le_one h.cont.continuousOn
    (show (0:ℝ) ∈ Ioo (K 0) (K 1) from ⟨hy',hz'⟩)
  have l (t : ℝ) (ht : t ∈ Ioo (0:ℝ) u) : sg (K t) = -1 :=
    if_pos (middle h hq' le_rfl hu.2.le hy'.le he.le t ht)
  have r (t : ℝ) (ht : t ∈ Ioo u 1) : sg (K t) = 1 := by
    apply if_neg
    intro ht'
    exact he.not_lt (middle h hq' le_rfl ht.2.le hy'.le ht'.le u ⟨hu.1,ht.1⟩)
  have v := ShapeInt.switch h.cont hu (-1) 1 l r 1 0
  rw [ShapeInt.one] at v
  have w : left q y z = -1/2 + (1-u)^2 := v.trans (by ring)
  have bu : 1-b = u := by nlinarith only [eb,w,hb.1,hu.2]
  rw [bu]
  exact he

variable {K v : ℝ → ℝ}

theorem slopes_lower (h : Local.Cell K v p) (lp : ∀ t ∈ Ioo (0:ℝ) 1, c ≤ p t)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    v a + c*(b-a) ≤ v b := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope v p hab h.slope.continuousOn
    (fun t ht => h.second t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩)
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at he
  have e := mul_le_mul_of_nonneg_right (lp t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩)
    (sub_nonneg.mpr hab.le)
  linarith only [he,e]

theorem support (h : Local.Cell K v p) (lp : ∀ t ∈ Ioo (0:ℝ) 1, c ≤ p t)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    K a + v a*(b-a) + c*(b-a)^2/2 ≤ K b ∧
    K b - v b*(b-a) + c*(b-a)^2/2 ≤ K a := by
  let f := fun t => K t - c*t^2/2
  let g := fun t => v t - c*t
  have hc : Continuous f := h.cont.sub ((continuous_const.mul (continuous_id'.pow 2)).div_const _)
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f (g t) t := by
    have ht' := h.first t ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
    refine (ht'.sub (((hasDerivAt_id' t).pow 2).const_mul c |>.div_const 2)).congr_deriv ?_
    unfold g
    ring
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f g hab hc.continuousOn hd
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at e
  unfold f g at e
  have l := slopes_lower h lp ha (ht.2.le.trans hb) ht.1
  have r := slopes_lower h lp (ha.trans ht.1.le) hb ht.2
  constructor
  · linarith only [e,mul_le_mul_of_nonneg_right l (sub_nonneg.mpr hab.le)]
  · linarith only [e,mul_le_mul_of_nonneg_right r (sub_nonneg.mpr hab.le)]

theorem single (hq : Continuous q) (hq' : ∀ t ∈ Ioo (0:ℝ) 1, 0 < q t)
    (lq : ∀ t ∈ Ioo (0:ℝ) 1, c ≤ q t) (hy : y < 0) (hz : 0 < z)
    (hb : b ∈ Ioo (0:ℝ) 1) (eb : left q y z = -1/2 + b^2) :
    c*b^2/2 ≤ z := by
  have e := rootR hq hq' hy hz hb eb
  have h := ShapeCore.cell hq y z
  have l := (between h hq' le_rfl (show 1-b ≤ 1 by linarith [hb.1])
    (sub_pos.mpr hb.2)).2
  rw [e,(values q y z).1,sub_zero] at l
  have hv : 0 < deriv (kernel q y z) (1-b) :=
    pos_of_mul_pos_left (by linarith : 0 < deriv (kernel q y z) (1-b) * (1-b))
      (sub_nonneg.mpr hb.2.le)
  have f := (support h lq (sub_nonneg.mpr hb.2.le) le_rfl (sub_lt_self (1:ℝ) hb.1)).1
  rw [e,(values q y z).2] at f
  linarith only [f,mul_pos hv hb.1]

theorem pair (hp : Continuous p) (hp' : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    (hq : Continuous q) (hq' : ∀ t ∈ Ioo (0:ℝ) 1, 0 < q t)
    (lp : ∀ t ∈ Ioo (0:ℝ) 1, c ≤ p t) (lq : ∀ t ∈ Ioo (0:ℝ) 1, c ≤ q t)
    (hx : 0 < x) (hy : y < 0) (hz : 0 < z)
    (ht : Physical.R p + y - x + (Physical.L q + y - z) ≤ 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ea : right p x y = -1/2 + a^2) (eb : left q y z = -1/2 + b^2) :
    c*b*(2-a)/2 ≤ z := by
  have ea' := rootL hp hp' hx hy ha ea
  have eb' := rootR hq hq' hy hz hb eb
  have g := ShapeCore.cell hp x y
  have h := ShapeCore.cell hq y z
  have jump : deriv (kernel p x y) 1 ≤ deriv (kernel q y z) 0 := by
    rw [(slopes hp x y).2,(slopes hq y z).1]
    linarith only [ht]
  have bound : 1-b ≤ 1 := (sub_lt_self (1:ℝ) hb.1).le
  have l := (support g lp ha.1.le le_rfl ha.2).2
  have r := (support h lq le_rfl bound (sub_pos.mpr hb.2)).2
  have m := slopes_lower h lq le_rfl bound (sub_pos.mpr hb.2)
  rw [ea',(values p x y).2] at l
  rw [eb',(values q y z).1] at r
  have d : c*(2-a-b)/2 ≤ deriv (kernel q y z) (1-b) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2-a-b by linarith [ha.2,hb.2])
    linarith only [l,r,mul_le_mul_of_nonneg_right jump (sub_nonneg.mpr ha.2.le),
      mul_le_mul_of_nonneg_right m (sub_nonneg.mpr ha.2.le)]
  have e := (support h lq (sub_nonneg.mpr hb.2.le) le_rfl (sub_lt_self (1:ℝ) hb.1)).1
  rw [eb',(values q y z).2] at e
  linarith only [e,mul_le_mul_of_nonneg_right d hb.1.le]

#print axioms rootL
#print axioms rootR
#print axioms slopes_lower
#print axioms support
#print axioms single
#print axioms pair
end
end Periodic.Curvature
