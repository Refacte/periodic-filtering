import ShapeCore
namespace Periodic.ShapeGeo
noncomputable section
open Set Physical
set_option maxHeartbeats 1200000
variable {K v p : ℝ → ℝ}

theorem increasing (h : Local.Cell K v p) (hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t) :
    StrictMonoOn v (Icc 0 1) := by
  intro a ha b hb hab
  have inc : Ioo a b ⊆ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨ha.1.trans_lt hx.1,hx.2.trans_le hb.2⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope v p hab h.slope.continuousOn
    (fun x hx => h.second x (inc hx))
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at he
  exact sub_pos.mp (he ▸ mul_pos (hp z (inc hz)) (sub_pos.mpr hab) : 0 < v b - v a)

theorem between (h : Local.Cell K v p) (hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    v a * (b-a) < K b-K a ∧ K b-K a < v b * (b-a) := by
  have inc : Ioo a b ⊆ Ioo (0:ℝ) 1 := fun x hx =>
    ⟨ha.trans_lt hx.1,hx.2.trans_le hb⟩
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope K v hab h.cont.continuousOn
    (fun x hx => h.first x (inc hx))
  have g := increasing h hp
  have hx : z ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (inc hz)
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at he
  rw [← he]
  exact ⟨mul_lt_mul_of_pos_right (g ⟨ha,hab.le.trans hb⟩ hx hz.1) (sub_pos.mpr hab),
    mul_lt_mul_of_pos_right (g hx ⟨ha.trans hab.le,hb⟩ hz.2) (sub_pos.mpr hab)⟩

theorem middle (h : Local.Cell K v p) (hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (h₁ : K a ≤ 0) (h₂ : K b ≤ 0)
    (t : ℝ) (ht : t ∈ Ioo a b) : K t < 0 := by
  have l := (between h hp ha (ht.2.le.trans hb) ht.1).2
  have r := (between h hp (ha.trans ht.1.le) hb ht.2).1
  rcases le_total (v t) 0 with e|e
  · linarith only [h₁,l,mul_nonpos_of_nonpos_of_nonneg e (sub_nonneg.mpr ht.1.le)]
  · linarith only [h₂,r,mul_nonneg e (sub_nonneg.mpr ht.2.le)]

theorem to_neg (h : Local.Cell K v p) (hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    (hx : 0 < K 0) (hy : K 1 < 0) :
    ∃ a ∈ Ioo (0:ℝ) 1, (∀ t ∈ Ioo (0:ℝ) a, 0 < K t) ∧ (∀ t ∈ Ioo a 1, K t < 0) := by
  obtain ⟨a,ha,he⟩ := intermediate_value_Ioo' zero_le_one h.cont.continuousOn
    (show (0:ℝ) ∈ Ioo (K 1) (K 0) from ⟨hy,hx⟩)
  refine ⟨a,ha,?_,middle h hp ha.1.le le_rfl he.le hy.le⟩
  intro t ht
  by_contra! hn
  exact he.not_lt (middle h hp ht.1.le le_rfl hn hy.le a ⟨ht.2,ha.2⟩)

theorem to_pos (h : Local.Cell K v p) (hp : ∀ t ∈ Ioo (0:ℝ) 1, 0 < p t)
    (hx : K 0 < 0) (hy : 0 < K 1) :
    ∃ a ∈ Ioo (0:ℝ) 1, (∀ t ∈ Ioo (0:ℝ) a, K t < 0) ∧ (∀ t ∈ Ioo a 1, 0 < K t) := by
  obtain ⟨a,ha,he⟩ := intermediate_value_Ioo zero_le_one h.cont.continuousOn
    (show (0:ℝ) ∈ Ioo (K 0) (K 1) from ⟨hx,hy⟩)
  refine ⟨a,ha,middle h hp le_rfl ha.2.le hx.le he.le,?_⟩
  intro t ht
  by_contra! hn
  exact he.not_lt (middle h hp le_rfl ht.2.le hx.le hn a ⟨ha.1,ht.1⟩)

#print axioms increasing
#print axioms between
#print axioms middle
#print axioms to_neg
#print axioms to_pos
end
end Periodic.ShapeGeo
