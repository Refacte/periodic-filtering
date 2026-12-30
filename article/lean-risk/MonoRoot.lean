import Local

namespace Periodic.MonoRoot
noncomputable section
open Set
set_option maxHeartbeats 1800000

def B (t : ℝ) := Real.sqrt (2*t+t^2)
def U (t : ℝ) := B t * (1+t)
def test (b u d : ℝ) := 2*u-u^2-(1-b)^2+d
def F (t : ℝ) := test (B t) (U t) (t^2)

theorem Bpos (t : ℝ) : 0 ≤ B t := Real.sqrt_nonneg _

theorem sq {t : ℝ} (ht : 0 ≤ t) : B t ^ 2 = 2*t+t^2 :=
  Real.sq_sqrt (by positivity)

theorem expansion {t : ℝ} (ht : 0 ≤ t) :
    F t = 2*(2+t)*B t - (1-t^2 + (1+(1+t)^2)*(2*t+t^2)) := by
  calc
    F t = 2*(2+t)*B t - (1-t^2 + (1+(1+t)^2)*B t^2) := by unfold F test U; ring
    _ = _ := by rw [sq ht]

theorem bracket :
    F 0.04025285268482859666 < 0 ∧ 0 < F 0.04025285268482859667 := by
  constructor
  · have s := sq (show (0:ℝ) ≤ 0.04025285268482859666 by norm_num)
    have h : B 0.04025285268482859666 < 0.2865763380304167856342 := by
      by_contra! w
      have z := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.2865763380304167856342) w 2
      linarith only [s,z]
    rw [expansion (by norm_num)]
    linarith only [h]
  · have s := sq (show (0:ℝ) ≤ 0.04025285268482859667 by norm_num)
    have h : 0.2865763380304167856703 < B 0.04025285268482859667 := by
      by_contra! w
      have z := pow_le_pow_left₀ (Bpos _) w 2
      linarith only [s,z]
    rw [expansion (by norm_num)]
    linarith only [h]

theorem small {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/10)) :
    B t ≤ 1/2 ∧ U t ≤ 1 := by
  have e := sq ht.1
  have h : B t ≤ 1/2 := by
    by_contra! w
    have v := pow_le_pow_left₀ ht.1 ht.2 2
    have z := pow_lt_pow_left₀ w (by norm_num : (0:ℝ) ≤ 1/2) (by decide : (2:ℕ) ≠ 0)
    linarith only [z,e,v,ht.2]
  have t' : 0 ≤ 1+t := by linarith [ht.1]
  exact ⟨h,by unfold U; linarith only [mul_le_mul_of_nonneg_right h t',ht.2]⟩

theorem monotone {a b u v x y : ℝ} (ha : a < b) (hb : b ≤ 1) (hu : u ≤ v)
    (hv : v ≤ 1) (hd : x ≤ y) : test a u x < test b v y := by
  have e := pow_lt_pow_left₀ (sub_lt_sub_left ha 1)
    (sub_nonneg.mpr hb) (by decide : (2:ℕ) ≠ 0)
  have g := mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ 2-u-v)
  unfold test
  linarith only [e,g,hd]

theorem rising : StrictMonoOn F (Icc (0:ℝ) (1/10)) := by
  intro t ht u hu h
  have e : B t < B u := by
    by_contra! w
    have g := pow_le_pow_left₀ (Bpos _) w 2
    have q := pow_le_pow_left₀ ht.1 h.le 2
    linarith only [sq ht.1,sq hu.1,g,q,h]
  have hi : 0 ≤ B u := Real.sqrt_nonneg _
  have hU : U t ≤ U u := mul_le_mul e.le (by linarith) (by linarith [ht.1]) hi
  exact monotone e (by linarith [(small hu).1]) hU (small hu).2 (pow_le_pow_left₀ ht.1 h.le _)

theorem critical :
    ∃! t ∈ Icc (0:ℝ) (1/10), F t = 0 := by
  have hc : Continuous F := by unfold F test U B; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Ioo
    (by norm_num : (0.04025285268482859666:ℝ) ≤ 0.04025285268482859667)
    hc.continuousOn (show (0:ℝ) ∈ Ioo _ _ from bracket)
  have h : t ∈ Icc (0:ℝ) (1/10) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  exact ⟨t,⟨h,he⟩,fun y hy => rising.injOn hy.1 h (hy.2.trans he.symm)⟩

theorem location {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/10)) (he : F t = 0) :
    t ∈ Ioo (0.04025285268482859666:ℝ) 0.04025285268482859667 ∧
    t^2 ∈ Ioo (0.001620292149266512762:ℝ) 0.001620292149266512764 ∧
    1/4 < B t := by
  have h₁ : 0.04025285268482859666 < t :=
    (rising.lt_iff_lt ⟨by norm_num,by norm_num⟩ ht).mp (bracket.1.trans_eq he.symm)
  have h₂ : t < 0.04025285268482859667 :=
    (rising.lt_iff_lt ht ⟨by norm_num,by norm_num⟩).mp (he.trans_lt bracket.2)
  have e := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.04025285268482859666) h₁.le 2
  have g := pow_le_pow_left₀ ht.1 h₂.le 2
  refine ⟨⟨h₁,h₂⟩,⟨by linarith only [e],by linarith only [g]⟩,?_⟩
  by_contra! w
  have v := pow_le_pow_left₀ (Bpos _) w 2
  linarith only [sq ht.1,e,h₁,v]

theorem depth {t a b d : ℝ} (ht : t ∈ Icc (0:ℝ) (1/10)) (he : F t = 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (eq : 2*d = a^2+b^2-1) (hl : d < (1-a)^2)
    (h : b ≤ 1/4 ∨ (b*(2-a) ≤ 1 ∧ 2*(b*(2-a))-(b*(2-a))^2 ≤ (1-b)^2-d)) :
    d < t^2 := by
  by_contra! hd
  have v : t < 1-a := by
    by_contra! w
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr ha.2.le) w 2,hd,hl]
  have w : B t < b := by
    by_contra! h'
    have e := pow_le_pow_left₀ hb.1.le h' 2
    have r := pow_lt_pow_left₀ (by linarith : a < 1-t) ha.1.le (by decide : (2:ℕ) ≠ 0)
    linarith only [sq ht.1,r,e,eq,hd]
  have hr : U t ≤ b*(2-a) := mul_le_mul w.le (by linarith) (by linarith [ht.1]) hb.1.le
  rcases h with h|⟨hu,h⟩
  · exact h.not_gt ((location ht he).2.2.trans w)
  · have e := monotone w hb.2.le hr hu hd
    unfold F test at he
    unfold test at e
    linarith only [e,h,he]

#print axioms Bpos
#print axioms sq
#print axioms expansion
#print axioms bracket
#print axioms small
#print axioms monotone
#print axioms rising
#print axioms critical
#print axioms location
#print axioms depth
end
end Periodic.MonoRoot
