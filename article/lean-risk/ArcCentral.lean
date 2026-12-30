import ArcPhysical
import ArcBridge

namespace Periodic.ArcCentral
noncomputable section
open Set ArcSecant ArcSigns
set_option maxHeartbeats 2500000

variable {p K L D F : ℝ → ℝ} {ℓ x y t e a b : ℝ}

theorem back (c : ConvexOn ℝ (Ici (-2:ℝ)) p) (hn : p 0=1) (hd : 1-p 1=ℓ)
    {v : ℝ} (h : v ∈ Icc (-2:ℝ) 0) : 1-ℓ*v ≤ p v := by
  have hp : 0 < 1-v := by linarith only [h.2]
  have g := c.2 (show v ∈ Ici (-2:ℝ) from h.1) (show (1:ℝ) ∈ Ici (-2:ℝ) by norm_num)
    (div_nonneg zero_le_one hp.le) (div_nonneg (neg_nonneg.mpr h.2) hp.le)
    (show 1/(1-v)+-v/(1-v)=1 by field_simp;ring)
  simp only [smul_eq_mul] at g
  rw [show 1/(1-v)*v+ -v/(1-v)*1=0 by field_simp;ring,hn] at g
  field_simp at g
  linarith only [g,congrArg (fun z => z*v) hd]

theorem front (c : ConvexOn ℝ (Ici (-2:ℝ)) p) (hn : p 0=1) (hd : 1-p 1=ℓ)
    {v : ℝ} (h : v ∈ Ioo (0:ℝ) 1) : p v ≤ 1-ℓ*v := by
  have g := c.2 (show (0:ℝ) ∈ Ici (-2:ℝ) by norm_num) (show (1:ℝ) ∈ Ici (-2:ℝ) by norm_num)
    (sub_nonneg.mpr h.2.le) h.1.le (sub_add_cancel 1 v)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,hn] at g
  linarith only [g,congrArg (fun z => z*v) hd]

theorem first (hc : Continuous p) (c : ConvexOn ℝ (Ici (-2:ℝ)) p)
    (hn : p 0=1) (hd : 1-p 1=ℓ)
    (ar : Arcs p x y t e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*x ≤ t*(1-e)*(3-ℓ*(1+t-e)) := by
  obtain ⟨u,hu,eq⟩ := ArcCubic.interpolation (ShapeCore.cell hc (x/2) (y/2)) (-ℓ)
    ar.tl (sub_le_self _ ar.el) ar.gap (ar.hitL hx) (ar.hitR hy) 0 ⟨le_rfl,zero_le_one⟩
  rw [(Physical.values _ _ _).1] at eq
  linarith only [eq,mul_le_mul_of_nonneg_right (front c hn hd hu)
    (mul_nonneg ar.tl (ar.tl.trans ar.gap.le))]

/-- The secant inequality (S) for the two cells incident to the depression
and the normalized next cell. Zero at the far endpoint is allowed. -/
theorem comparison (hc : Continuous p) (c : ConvexOn ℝ (Ici (-2:ℝ)) p)
    (hn : p 0=1) (hd : 1-p 1=ℓ)
    (g : Local.Cell K D (fun u => p (u-2))) (h : Local.Cell L F (fun u => p (u-1)))
    (join : K 1 = L 0) (jump : D 1 ≤ F 0)
    (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1)
    (ka : K a=0) (lb : L (1-b)=0) (matchEnd : L 1=x/2)
    (ar : Arcs p x y t e) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (2-a)*b*(3+ℓ*(2-a+b)) ≤ t*(1-e)*(3-ℓ*(1+t-e)) := by
  have m := ArcBridge.central (q:=1) (ℓ:=ℓ) g h (by
    intro u hu
    linarith only [back c hn hd (show u-2 ∈ Icc (-2:ℝ) 0 from
      ⟨by linarith only [hu.1],by linarith only [hu.2]⟩)]) (by
    intro u hu
    linarith only [back c hn hd (show u-1 ∈ Icc (-2:ℝ) 0 from
      ⟨by linarith only [hu.1],by linarith only [hu.2]⟩)])
    join jump ha hb ka lb
  rw [matchEnd] at m
  linarith only [m,first hc c hn hd ar hx hy]

#print axioms back
#print axioms front
#print axioms first
#print axioms comparison
end
end Periodic.ArcCentral
