import KernelLimit
namespace Periodic.UniPoint
noncomputable section
open Frame Physical Grid Set KernelLimit
set_option maxHeartbeats 1800000
variable {p : ℝ → ℝ} {x z : Path}

structure Limit (p : ℝ → ℝ) (x z : Path) : Prop where
  origin : x 0 = 0
  start : z 0 = 0
  upper : ∀ i, z i ≤ 0
  iso : ∀ i, z i < 0 → x i ≤ 0 ∧ z (i-1) = 0 ∧ z (i+1) = 0
  bal : ∀ i, 0 < i → z (i-1) + z (i+1) - 2*z i =
    B (cells p) x (i-1) + A (cells p) x i

theorem law (h : Regular p) (x : Path) (i : ℕ) :
    Laws (cells p i) (x i) (x (i+1)) :=
  Shape.laws (FiniteDual.continuous_cells h.cont (i+1) i (by omega)) (fun _ _ => h.pos _) _ _

theorem depressed (h : Regular p) (g : Limit p x z) {i : ℕ} (hi : z i < 0) :
    0 < x (i-1) ∧ 0 < x (i+1) := by
  obtain ⟨h₀,h₁,h₂⟩ := g.iso i hi
  have hp : 0 < i := Nat.pos_of_ne_zero fun e => hi.ne (e ▸ g.start)
  have e := g.bal i hp
  have kl := law h x (i-1)
  have kr := law h x i
  have b : B (cells p) x (i-1) ≤ 1/2 := kl.rb.2
  have a : A (cells p) x i ≤ 1/2 := kr.lb.2
  constructor
  · by_contra! w
    have f : B (cells p) x (i-1) = -1/2 := (kl.neg w (by rwa [Nat.sub_add_cancel hp])).2
    linarith
  · by_contra! w
    have f : A (cells p) x i = -1/2 := (kr.neg h₀ w).1
    linarith

theorem low (h : Regular p) (g : Limit p x z) (i : ℕ) :
    ∃ t ∈ Ioo (0:ℝ) 1, kernel (cells p i) (x i) (x (i+1)) t < 0 := by
  by_contra! w
  have sg1 (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      sg (kernel (cells p i) (x i) (x (i+1)) t) = 1 := if_neg (w t ht).not_gt
  have a : A (cells p) x i = 1/2 := by
    have t := ShapeInt.constant zero_le_one 1 sg1 1 0
    rw [ShapeInt.one] at t
    exact t.trans (by norm_num)
  have b : B (cells p) x i = 1/2 := by
    have t := ShapeInt.constant zero_le_one 1 sg1 0 1
    rw [ShapeInt.two] at t
    exact t.trans (by norm_num)
  by_cases h₁ : 0 < x (i+1)
  · have t : z (i+1) = 0 := (g.upper _).eq_or_lt.resolve_right
      (fun ht => h₁.not_ge (g.iso _ ht).1)
    have u : -1/2 < A (cells p) x (i+1) := (law h x _).posL h₁
    have e := g.bal (i+1) (by omega)
    rw [Nat.add_sub_cancel] at e
    linarith only [u,t,e,b,g.upper i,g.upper (i+1+1)]
  have h₂ : 0 < x i := by
    by_contra! w'
    have t : A (cells p) x i = -1/2 := ((law h x _).neg w' (le_of_not_gt h₁)).1
    linarith
  have ip : 0 < i := Nat.pos_of_ne_zero fun e => h₂.ne' (e ▸ g.origin)
  have t : z i = 0 := (g.upper _).eq_or_lt.resolve_right
    (fun ht => h₂.not_ge (g.iso _ ht).1)
  have u : -1/2 < B (cells p) x (i-1) :=
    (law h x _).posR (by rwa [Nat.sub_add_cancel ip])
  linarith only [u,t,g.bal i ip,a,g.upper (i-1),g.upper (i+1)]

theorem left_lt {K : ℝ → ℝ} (h : Continuous K)
    (hn : ∃ t ∈ Ioo (0:ℝ) 1, K t < 0) :
    (∫ t in (0:ℝ)..1, (1-t)*sg (K t)) < 1/2 := by
  have hw : Continuous (fun t : ℝ => 1-t) := continuous_const.sub continuous_id'
  let u := fun t => (1-t)*(1+max (-1) (min 0 (K t)))
  have hu : Continuous u := by unfold u; fun_prop
  rw [← ShapeInt.weights.1]
  apply lt_of_le_of_lt (intervalIntegral.integral_mono_on zero_le_one
    (ShapeInt.integrable h hw _ _) (hu.intervalIntegrable _ _) ?_)
  · apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hu.continuousOn hw.continuousOn
    · intro t ht
      have h' : max (-1) (min 0 (K t)) ≤ 0 := max_le (by norm_num) (min_le_left _ _)
      unfold u
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h']
    · obtain ⟨t,ht,hk⟩ := hn
      have h' : max (-1) (min 0 (K t)) < 0 := max_lt (by norm_num) ((min_le_right _ _).trans_lt hk)
      refine ⟨t,Ioo_subset_Icc_self ht,?_⟩
      unfold u
      linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr ht.2) h']
  · intro t ht
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ht.2)
    unfold sg
    split
    · linarith only [le_max_left (-1:ℝ) (min 0 (K t))]
    · rename_i hn'
      rw [min_eq_left (le_of_not_gt hn'),max_eq_right (by norm_num : (-1:ℝ) ≤ 0)]
      norm_num

theorem high (h : Regular p) (g : Limit p x z) (i : ℕ) : 0 < x i ∨ 0 < x (i+1) := by
  by_contra! w
  have a : A (cells p) x (i+1) < 1/2 := left_lt
    (ShapeCore.cell (FiniteDual.continuous_cells h.cont (i+2) (i+1) (by omega)) _ _).cont
    (low h g (i+1))
  have b : B (cells p) x i = -1/2 := ((law h x i).neg w.1 w.2).2
  have t : z i = 0 := (g.upper _).eq_or_lt.resolve_right
    (fun ht => w.2.not_gt (depressed h g ht).2)
  have u : z (i+1+1) = 0 := (g.upper _).eq_or_lt.resolve_right
    (fun ht => w.2.not_gt (depressed h g ht).1)
  have e := g.bal (i+1) (by omega)
  rw [Nat.add_sub_cancel] at e
  linarith only [e,t,u,a,b,g.upper (i+1)]

#print axioms law
#print axioms depressed
#print axioms low
#print axioms left_lt
#print axioms high
end
end Periodic.UniPoint
