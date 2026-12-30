import ProfileFormula
namespace Periodic.ProfileD
noncomputable section
open ProfileCell ProfileFormula Set
set_option maxHeartbeats 2600000

def D : ℤ := 10000000000000000000000000000
def v (x : ℤ) : ℝ := (x:ℝ)/10000000000000000000000000000

def box (x : ℤ) : Bool := decide (0 < x ∧ 4*x < D)
def minus (x y z p q : ℤ) : Bool := decide
  (p^2 ≤ (D+x-y)^2-4*x*D ∧ q^2 ≤ (D+y-z)^2-4*y*D ∧
    D^2 ≤ (D+x-y)*p+(D-y+z)*q)
def plus (x y z p q : ℤ) : Bool := decide
  (0 ≤ p ∧ 0 ≤ q ∧ (D+x-y)^2-4*x*D ≤ p^2 ∧ (D+y-z)^2-4*y*D ≤ q^2 ∧
    (D+x-y)*p+(D-y+z)*q ≤ D^2)

variable {x y z p q : ℤ}
theorem small (hx : box x = true) : v x ∈ Ioo (0:ℝ) (1/4) := by
  unfold box at hx
  obtain ⟨h,g⟩ := of_decide_eq_true hx
  have h' : (0:ℝ) < (x:ℝ) := by exact_mod_cast h
  have g' : (4:ℝ)*x < D := by exact_mod_cast g
  unfold v
  norm_num [D] at g'
  constructor <;> linarith

theorem low (hx : box x = true) (hy : box y = true) (hz : box z = true)
    (h : minus x y z p q = true) : b (v x) (v y) + a (v y) (v z) ≤ 0 := by
  rw [(explicit (small hx) (small hy)).2,(explicit (small hy) (small hz)).1]
  unfold minus at h
  obtain ⟨hp,hq,he⟩ := of_decide_eq_true h
  have hp' : (p:ℝ)^2 ≤ ((D:ℝ)+x-y)^2-4*x*D := by exact_mod_cast hp
  have hq' : (q:ℝ)^2 ≤ ((D:ℝ)+y-z)^2-4*y*D := by exact_mod_cast hq
  have he' : (D:ℝ)^2 ≤ ((D:ℝ)+x-y)*p+((D:ℝ)-y+z)*q := by exact_mod_cast he
  norm_num [D] at hp' hq' he'
  have p1 : v p ≤ width (v x) (v y) := by
    apply Real.le_sqrt_of_sq_le
    unfold v
    linarith only [hp']
  have q1 : v q ≤ width (v y) (v z) := by
    apply Real.le_sqrt_of_sq_le
    unfold v
    linarith only [hq']
  have e1 : 1 ≤ (1+v x-v y)*v p + (1-v y+v z)*v q := by
    unfold v
    linarith only [he']
  have l := mul_le_mul_of_nonneg_left p1 (by linarith [(small hx).1,(small hy).2] : 0 ≤ 1+v x-v y)
  have r := mul_le_mul_of_nonneg_left q1 (by linarith [(small hz).1,(small hy).2] : 0 ≤ 1-v y+v z)
  linarith only [l,r,e1]

theorem high (hx : box x = true) (hy : box y = true) (hz : box z = true)
    (h : plus x y z p q = true) : 0 ≤ b (v x) (v y) + a (v y) (v z) := by
  rw [(explicit (small hx) (small hy)).2,(explicit (small hy) (small hz)).1]
  unfold plus at h
  obtain ⟨u,w,hp,hq,he⟩ := of_decide_eq_true h
  have hp' : ((D:ℝ)+x-y)^2-4*x*D ≤ (p:ℝ)^2 := by exact_mod_cast hp
  have hq' : ((D:ℝ)+y-z)^2-4*y*D ≤ (q:ℝ)^2 := by exact_mod_cast hq
  have he' : ((D:ℝ)+x-y)*p+((D:ℝ)-y+z)*q ≤ (D:ℝ)^2 := by exact_mod_cast he
  norm_num [D] at hp' hq' he'
  have p1 : width (v x) (v y) ≤ v p := by
    apply Real.sqrt_le_iff.mpr
    unfold v
    exact ⟨by positivity, by linarith only [hp']⟩
  have q1 : width (v y) (v z) ≤ v q := by
    apply Real.sqrt_le_iff.mpr
    unfold v
    exact ⟨by positivity, by linarith only [hq']⟩
  have e1 : (1+v x-v y)*v p + (1-v y+v z)*v q ≤ 1 := by
    unfold v
    linarith only [he']
  have l := mul_le_mul_of_nonneg_left p1 (by linarith [(small hx).1,(small hy).2] : 0 ≤ 1+v x-v y)
  have r := mul_le_mul_of_nonneg_left q1 (by linarith [(small hz).1,(small hy).2] : 0 ≤ 1-v y+v z)
  linarith only [l,r,e1]

#print axioms small
#print axioms low
#print axioms high
end
end Periodic.ProfileD
