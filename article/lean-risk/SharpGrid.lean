import Cubic
import ShapeInt

namespace Periodic.SharpGrid
noncomputable section
open Cubic Frame Physical
set_option maxHeartbeats 2800000
variable {δ : ℝ}

theorem outer_sign (hd : valid δ) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (t < 1-δ → sg (outer δ t) = -1) ∧ (1-δ < t → sg (outer δ t) = 1) := by
  have hb := (parameters hd).2.2.1
  have hm : 0 < 1/2+b δ*(1+δ)+b δ*(1-t) := by
    have := hd.1
    have := sub_pos.mpr ht.2
    positivity
  constructor
  · intro hh
    exact if_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht.1 (sub_neg.mpr hh)) hm)
  · intro hh
    exact if_neg (not_lt.mpr (mul_pos (mul_pos ht.1 (sub_pos.mpr hh)) hm).le)

theorem middle_sign (hd : valid δ) (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (t < a δ → sg (middle δ t) = 1) ∧ (a δ < t → sg (middle δ t) = -1) := by
  have hh := (bounds hd).2.2.1
  constructor
  · intro hl
    have e : h δ < 1-t := by unfold h;linarith
    exact if_neg (not_lt.mpr (div_pos (sub_pos.mpr (by nlinarith)) (by norm_num)).le)
  · intro hr
    have e : 1-t < h δ := by unfold h;linarith
    exact if_pos (div_neg_of_neg_of_pos (sub_neg.mpr (by nlinarith [ht.2])) (by norm_num))

theorem Price (δ : ℝ) (i : ℕ) {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1)
    (u v : ℝ) (hl : ∀ t ∈ Set.Ioo 0 q, sg (K δ i t) = u)
    (hr : ∀ t ∈ Set.Ioo q 1, sg (K δ i t) = v) :
    Frame.A (p δ) (x δ) i = (q-q^2/2)*u + (1/2-q+q^2/2)*v ∧
    Frame.B (p δ) (x δ) i = q^2/2*u + (1-q^2)/2*v := by
  have hc : Continuous (K δ i) := continuous_iff_continuousAt.mpr fun t =>
    (kernel_deriv (cont δ i) _ _ t).continuousAt
  have e := ShapeInt.switch hc hq u v hl hr
  have l := e 1 0
  have r := e 0 1
  rw [ShapeInt.one] at l
  rw [ShapeInt.two] at r
  change (∫ t in (0:ℝ)..1, (1-t) * sg (K δ i t)) = _ ∧
    (∫ t in (0:ℝ)..1, t * sg (K δ i t)) = _
  rw [l,r]; constructor <;> ring

theorem prices (hd : valid δ) :
    Frame.B (p δ) (x δ) 0 = -1/2+2*δ-δ^2 ∧
    Frame.A (p δ) (x δ) 1 = 1/2-(h δ)^2 ∧
    Frame.B (p δ) (x δ) 1 = -1/2+(a δ)^2 ∧
    Frame.A (p δ) (x δ) 2 = -1/2+(a δ)^2 ∧
    Frame.B (p δ) (x δ) 2 = 1/2-(h δ)^2 ∧
    Frame.A (p δ) (x δ) 3 = -1/2+2*δ-δ^2 := by
  have hq : 1-δ ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hd.2],by linarith [hd.1]⟩
  obtain ⟨ha,hb,hc,he⟩ := bounds hd
  have t0 := Price δ 0 hq (-1) 1
    (fun t ht => by rw [(pieces hd t).1];exact (outer_sign hd t ⟨ht.1,ht.2.trans hq.2⟩).1 ht.2)
    (fun t ht => by rw [(pieces hd t).1];exact (outer_sign hd t ⟨hq.1.trans ht.1,ht.2⟩).2 ht.1)
  have t1 := Price δ 1 (show a δ ∈ Set.Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩) 1 (-1)
    (fun t ht => by rw [(pieces hd t).2.1];exact (middle_sign hd t ⟨ht.1,by linarith [ht.2]⟩).1 ht.2)
    (fun t ht => by rw [(pieces hd t).2.1];exact (middle_sign hd t ⟨by linarith [ht.1],ht.2⟩).2 ht.1)
  have t2 := Price δ 2 (show h δ ∈ Set.Ioo (0:ℝ) 1 from ⟨by linarith,by linarith⟩) (-1) 1
    (fun t ht => by
      rw [(pieces hd t).2.2.1]
      exact (middle_sign hd (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).2 (by unfold h at ht; linarith [ht.2]))
    (fun t ht => by
      rw [(pieces hd t).2.2.1]
      exact (middle_sign hd (1-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩).1 (by unfold h at ht; linarith [ht.1]))
  have t3 := Price δ 3 (show δ ∈ Set.Ioo (0:ℝ) 1 from ⟨hd.1,by linarith [hd.2]⟩) 1 (-1)
    (fun t ht => by
      rw [(pieces hd t).2.2.2]
      exact (outer_sign hd (1-t) ⟨by linarith [ht.2,hd.2],by linarith [ht.1]⟩).2 (by linarith [ht.2]))
    (fun t ht => by
      rw [(pieces hd t).2.2.2]
      exact (outer_sign hd (1-t) ⟨by linarith [ht.2],by linarith [ht.1,hd.1]⟩).1 (by linarith [ht.1]))
  rw [t0.2,t1.1,t1.2,t2.1,t2.2,t3.1]
  unfold h
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring⟩

theorem taps (δ : ℝ) :
    Frame.tap (p δ) 4 (x δ) 0 = 1/2 + 2*b δ - C δ ∧
    Frame.tap (p δ) 4 (x δ) 1 = 1 + b δ + 2*C δ + (h δ)^2/2 ∧
    Frame.tap (p δ) 4 (x δ) 2 = 0 ∧
    Frame.tap (p δ) 4 (x δ) 3 = 1 + b δ + 2*C δ + (h δ)^2/2 ∧
    Frame.tap (p δ) 4 (x δ) 4 = 1/2 + 2*b δ - C δ := by
  have e1 (c B : ℝ) := (masses c B).1
  have e2 (c B : ℝ) := (masses c B).2
  norm_num [Frame.tap,p,x,e1,e2,C]
  repeat' first | constructor | ring

theorem admissible (δ : ℝ) : Quartic.admits 4 (x δ) := by
  refine ⟨by simp [x],?_⟩
  intro i hi
  simp only [x,if_neg (show ¬(i=1 ∨ i=3) by omega),if_neg (show i≠2 by omega)]

theorem all_taps (hd : valid δ) (i : ℕ) (hi : i ≤ 4) : 0 ≤ Frame.tap (p δ) 4 (x δ) i := by
  obtain ⟨e0,e1,e2,e3,e4⟩ := taps δ
  obtain ⟨hc,hc',hb,_⟩ := parameters hd
  interval_cases i <;> linarith [sq_nonneg (h δ)]

theorem pair (hd : valid δ) {D : ℝ} (hD : depth δ ≤ D) :
    Stationary (p δ) 4 D (x δ) (z δ) := by
  have hdep := (depth_bounds hd).1
  refine ⟨admissible δ,?_,?_,?_⟩
  · intro i _
    unfold z
    split <;> constructor <;> linarith
  · intro i hi
    rw [Risk.loss,max_eq_right (neg_nonpos.mpr (all_taps hd i hi)),mul_zero]
    by_cases ht : i = 2
    · rw [ht,(taps δ).2.2.1,zero_mul]
    · simp [z,ht]
  · intro i hlo hhi
    obtain ⟨e0,e1,e1',e2,e2',e3⟩ := prices hd
    have h1 : 2*δ-δ^2-(h δ)^2 = -depth δ := by unfold depth h a; ring
    have h2 : (-1/2+(a δ)^2) + (-1/2+(a δ)^2) = 2*depth δ := by unfold depth;ring
    interval_cases i <;> norm_num [z,e0,e1,e1',e2,e2',e3] <;> linarith

#print axioms outer_sign
#print axioms middle_sign
#print axioms Price
#print axioms prices
#print axioms taps
#print axioms admissible
#print axioms all_taps
#print axioms pair
end
end Periodic.SharpGrid
