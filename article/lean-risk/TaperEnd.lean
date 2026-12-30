import TaperHeight
import TaperMoment
import MonoClip

namespace Periodic.TaperEnd
noncomputable section
open Grid Frame TaperMoment Set
set_option maxHeartbeats 2100000
variable {N m : ℕ} {P : Physical.Cells} {D : ℝ} {x z : Path}
variable {Y M l r q u v : ℝ} {p : ℝ → ℝ}

/-- The three rows of the persistence test, with the auxiliary moment
J kept common to the two bounds in each row. -/
def Rows (Y M : ℝ) : Prop :=
  ∃ J : ℝ, 0 ≤ J ∧
    ((Y+J ≤ 0.015 ∧ M ≤ 0.139 + 5.5*J) ∨
     (Y+J ≤ 0.015 ∧ M ≤ 13*J) ∨
     (Y+J ≤ 0.0074 ∧ M ≤ 0.194 + 6.7*J))

def test (Y M t : ℝ) := Y + (M-0.35)*t + t^2/2

theorem small (h : Rows Y M) : Y ≤ 0.015 := by
  obtain ⟨J,hj,h⟩ := h
  rcases h with h|h|h <;> linarith [h.1]

theorem window (hy : 0 ≤ Y) (h : Rows Y M) :
    ∃ l r : ℝ, 0 ≤ l ∧ r ≤ 1 ∧ l < r ∧ 1/2-2*(r-l)+r^2-l^2 < 0.275 ∧
      test Y M l < 0 ∧ test Y M r < 0 := by
  obtain ⟨J,hj,h⟩ := h
  rcases h with h|h|h
  · refine ⟨0.10,0.24,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;>
      unfold test <;> linarith [h.1,h.2]
  · refine ⟨0.10,0.24,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;>
      unfold test <;> linarith [h.1,h.2]
  · refine ⟨0.07,0.205,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_⟩ <;>
      unfold test <;> linarith [h.1,h.2]

theorem interior (hl : test Y M l < 0) (hr : test Y M r < 0)
    {t : ℝ} (ht : t ∈ Ioo l r) : test Y M t < 0 := by
  have a := sub_pos.mpr ht.1
  have b := sub_pos.mpr ht.2
  have c := sub_pos.mpr (ht.1.trans ht.2)
  by_contra! hn
  have e : (r-l)*test Y M t = (r-t)*test Y M l + (t-l)*test Y M r -
      (r-l)*(r-t)*(t-l)/2 := by unfold test; ring
  linarith only [e,mul_nonneg c.le hn,mul_neg_of_pos_of_neg b hl,
    mul_neg_of_pos_of_neg a hr,mul_pos (mul_pos c b) a]

theorem low (hp : Continuous p) (hq : 0 < q) (hu : ∀ t ∈ Ioo (0:ℝ) 1, p t ≤ q)
    (hx : 0 ≤ u) (hy : v ≤ 0.15*q) (h : Rows (u/q) (loss p q)) :
    Frame.left p u v < 0.275 := by
  obtain ⟨l,r,hl,hr,hlr,ha,h₀,h₁⟩ := window (div_nonneg hx hq.le) h
  refine lt_of_le_of_lt (deficit (ShapeCore.cell hp u v).cont hl hr hlr.le ?_) ha
  intro t ht
  have e : Physical.kernel p u v t / q < 0 :=
    lt_of_le_of_lt (upper hp hq hu hx hy ⟨hl.trans ht.1.le,ht.2.le.trans hr⟩) (interior h₀ h₁ ht)
  rwa [div_lt_iff₀ hq,zero_mul] at e

theorem obstruction (g : Stationary P N D x z) (law : Contacts.Lawful P N x)
    (hp : ∀ i < N, Continuous (P i)) (hpos : ∀ i < N, ∀ t ∈ Ioo (0:ℝ) 1, 0 < P i t)
    (hm : m < N) (hq : 0 < q)
    (hu : ∀ i, m ≤ i → i < N → ∀ t ∈ Ioo (0:ℝ) 1, P i t ≤ q)
    (hx : 0 ≤ x m) (ha : 0.275 < A P x m) (h : Rows (x m/q) (loss (P m) q)) :
    False := by
  have hh : x m ≤ q/4 := by linarith only [(div_le_iff₀ hq).mp (small h),hq]
  have e := TaperHeight.height g law hp hpos hm hq hu hx hh ha
  exact (low (hp _ hm) hq (hu m le_rfl hm) hx e.le h).not_ge ha.le

#print axioms small
#print axioms window
#print axioms interior
#print axioms low
#print axioms obstruction
end
end Periodic.TaperEnd
