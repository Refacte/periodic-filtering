import DirectGreen
import ArcQuadratic
namespace Periodic.DirectRoot
noncomputable section
open Set Physical DirectMoment DirectGreen
set_option maxHeartbeats 2300000
variable {p : ℝ → ℝ} {x y t e Q : ℝ}
variable (hp : Continuous p) (h : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ p u)
include hp h

theorem entering (hm : AntitoneOn p (Icc 0 1)) (he : e ∈ Ioo (0:ℝ) 1)
    (hk : kernel p x y (1-e) = 0) :
    e*((1-e)^2*R p-x) ≤ (1-e)*y ∧ (1-e)*y ≤ e*(R p-x) := by
  have ht : 1-e ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr he.2,sub_lt_self _ he.1⟩
  have ht' := Ioo_subset_Icc_self ht
  have hl := mul_le_mul_of_nonneg_left (scaled hp hm ht) he.1.le
  constructor
  · linarith only [hl,lower hp h ht' x y,hk]
  linarith only [upper hp h ht' x y,hk]

theorem starting (ht : t ∈ Icc (0:ℝ) 1) (hy : 0 ≤ y) (hk : kernel p x y t = 0) :
    (1-t)*x ≤ t*(∫ u in (0:ℝ)..1, p u) := by
  linarith only [initial hp h ht x y,mul_nonneg ht.1 hy,hk]

theorem preceding (ht : t ∈ Icc (0:ℝ) 1) (hk : kernel p x y t = 0)
    (hq : 0 ≤ Q) (hq' : ∀ u ∈ Icc t 1, p u ≤ Q) :
    (1-t)*(R p-(1-t)*Q)+t*(-y) ≤ (1-t)*x := by
  have a := mul_le_mul_of_nonneg_left (miss hp ht hq hq') (sub_nonneg.mpr ht.2)
  linarith only [a,lower hp h ht x y,hk]

theorem midpoint (hk : 0 ≤ kernel p x y (1/2)) :
    part p (1/2) ≤ x+y := by
  have ht : 1/2 ∈ Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  linarith only [lower hp h ht x y,hk]

theorem endpoint (ht : t ∈ Ioo (0:ℝ) 1) (hy : 0 ≤ y) (hk : kernel p x y t = 0) :
    x ≤ R p := by
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr ht.2)).mp
  linarith only [upper hp h (Ioo_subset_Icc_self ht) x y,hk,mul_nonneg ht.1.le hy]

omit h in
theorem last (he : e ∈ Ioo (0:ℝ) 1) (hk : kernel p x y (1-e) = 0)
    (hq : ∀ u ∈ Ioo (0:ℝ) 1, p u ≤ Q) :
    (1-e)*y ≤ e*((1-e)*Q/2+max 0 (-x)) := by
  have ht : 1-e ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr he.2,sub_lt_self _ he.1⟩
  have g := ArcQuadratic.firstRoot (x:=2*x) (y:=2*y) hp ht (by simpa using hk)
  obtain ⟨u,hu,eq⟩ := g
  linarith only [eq,mul_le_mul_of_nonneg_right (hq u hu) (mul_nonneg ht.1.le he.1.le),
    mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (-x)) he.1.le]

#print axioms entering
#print axioms starting
#print axioms preceding
#print axioms midpoint
#print axioms endpoint
#print axioms last
end
end Periodic.DirectRoot
