import MonoRoot

namespace Periodic.MonoParam
noncomputable section
open Set MonoRoot
set_option maxHeartbeats 1800000

def A (d b : ℝ) := Real.sqrt (1+2*d-b^2)
def G (d b : ℝ) := test b (b*(2-A d b)) d

theorem edge {r : ℝ} (h : r ∈ Icc (0:ℝ) (1/10)) :
    G (r^2) (B r) = F r := by
  have es : 1+2*r^2-(B r)^2 = (1-r)^2 := by linarith [sq h.1]
  have e : A (r^2) (B r) = 1-r :=
    by unfold A; rw [es,Real.sqrt_sq (by linarith [h.2])]
  unfold G F U
  rw [e, show 2-(1-r) = 1+r by ring]

theorem arcs {r b : ℝ} (hr : r ∈ Ioo (0:ℝ) 0.041)
    (hb : b ∈ Ioc (B r) 0.3) :
    A (r^2) b ∈ Ioo 0.95 (1-r) ∧
    (A (r^2) b)^2+b^2-1 = 2*r^2 := by
  have h₁ := pow_le_pow_left₀ ((Bpos _).trans hb.1.le) hb.2 2
  have h₂ := pow_lt_pow_left₀ hb.1 (Bpos _) (by decide : (2:ℕ) ≠ 0)
  have e : A (r^2) b ^ 2 = 1+2*r^2-b^2 := Real.sq_sqrt (by linarith only [sq_nonneg r,h₁])
  have z : 0 ≤ A (r^2) b := Real.sqrt_nonneg _
  refine ⟨⟨?_,?_⟩,by linarith only [e]⟩
  · by_contra! h
    linarith only [e,h₁,sq_nonneg r,pow_le_pow_left₀ z h 2]
  · by_contra! h
    linarith only [e,h₂,sq hr.1.le,pow_le_pow_left₀ (by linarith [hr.2] : 0 ≤ 1-r) h 2]

theorem rangeB {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 0.041) : B r < 0.3 := by
  by_contra! h
  linarith only [sq hr.1.le,hr.2,pow_le_pow_left₀ hr.1.le hr.2.le 2,
    pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.3) h 2]

theorem right {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 0.041) :
    0 < G (r^2) 0.3 := by
  have h := (arcs hr (show (0.3:ℝ) ∈ Ioc (B r) 0.3 from ⟨rangeB hr,le_rfl⟩)).1
  have e : 0.3 ≤ 0.3*(2-A (r^2) 0.3) := by linarith [hr.1,h.2]
  have f : 0.3*(2-A (r^2) 0.3) < 1 := by linarith [h.1]
  have z := mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 2-0.3-0.3*(2-A (r^2) 0.3) by linarith)
  unfold G test
  linarith only [sq_nonneg r,z]

theorem sharp {t d : ℝ} (ht : t ∈ Icc (0:ℝ) (1/10)) (he : F t = 0)
    (hd : d ∈ Ioo 0 (t^2)) :
    ∃ a b q δ : ℝ, a ∈ Ioo 0.95 1 ∧ b ∈ Ioo 0 0.3 ∧ q ∈ Ioo 0 1 ∧
    δ ∈ Ioo 0 (1/32) ∧ q = b*(2-a) ∧
    2*δ-δ^2-(1-a)^2 = -d ∧ a^2+b^2-1 = 2*d ∧ 2*q-q^2-(1-b)^2 = -d := by
  let r := Real.sqrt d
  have es : r^2=d := Real.sq_sqrt hd.1.le
  have e : r < t := by
    by_contra! h
    linarith only [pow_le_pow_left₀ ht.1 h 2,es,hd.2]
  have hr : r ∈ Ioo (0:ℝ) 0.041 :=
    ⟨Real.sqrt_pos.2 hd.1, by linarith [(location ht he).1.2]⟩
  have hs : r ∈ Icc (0:ℝ) (1/10) := ⟨hr.1.le,e.le.trans ht.2⟩
  have low : G (r^2) (B r) < 0 := by
    rw [edge hs]
    exact (rising hs ht e).trans_eq he
  have c : Continuous (G (r^2)) := by unfold G A test; fun_prop
  obtain ⟨b,hb,hg⟩ := intermediate_value_Ioo (rangeB hr).le c.continuousOn
    (show (0:ℝ) ∈ Ioo _ _ from ⟨low,right hr⟩)
  let a := A (r^2) b
  let q := b*(2-a)
  have ha : a ∈ Ioo 0.95 (1-r) := (arcs hr ⟨hb.1,hb.2.le⟩).1
  have hba := (arcs hr ⟨hb.1,hb.2.le⟩).2
  have hb' : b ∈ Ioo (0:ℝ) 0.3 := ⟨(Bpos _).trans_lt hb.1,hb.2⟩
  have ha' : a ∈ Ioo (0:ℝ) 1 := ⟨by linarith [ha.1],by linarith [ha.2,hr.1]⟩
  have hq : q ∈ Ioo (0:ℝ) 1 := by
    have x : 0 < 2-a := by linarith [ha'.2]
    refine ⟨mul_pos hb'.1 x,?_⟩
    unfold q
    linarith only [mul_lt_mul_of_pos_right hb.2 x,ha.1]
  have L : 0 < (1-a)^2-d := by
    have h := pow_lt_pow_left₀ (show r < 1-a by linarith [ha.2]) hr.1.le (by decide : (2:ℕ) ≠ 0)
    linarith only [h,es]
  have H : (1-a)^2-d < 2*(1/32)-(1/32)^2 := by
    have h := pow_le_pow_left₀ (sub_nonneg.mpr ha'.2.le)
      (show 1-a ≤ 0.05 by linarith [ha.1]) 2
    linarith only [h,hd.1]
  have c' : Continuous (fun x : ℝ => 2*x-x^2) := by fun_prop
  obtain ⟨δ,hδ,hj⟩ := intermediate_value_Ioo (by norm_num : (0:ℝ) ≤ 1/32)
    c'.continuousOn (show (1-a)^2-d ∈ Ioo _ _ from ⟨by simpa using L,H⟩)
  refine ⟨a,b,q,δ,⟨ha.1,ha'.2⟩,hb',hq,hδ,rfl,?_,?_,?_⟩
  · dsimp only at hj
    linarith only [hj]
  · exact hba.trans (by rw [es])
  · change 2*q-q^2-(1-b)^2+r^2=0 at hg
    linarith only [hg,es]

#print axioms edge
#print axioms arcs
#print axioms rangeB
#print axioms right
#print axioms sharp
end
end Periodic.MonoParam
