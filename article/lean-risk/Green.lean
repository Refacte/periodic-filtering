import Local

open MeasureTheory
namespace Periodic.Local
noncomputable section

theorem green_point {K D W : ℝ → ℝ} (g : Cell K D W) {m : ℝ}
    (h0 : K 0 = 0) (h1 : K 1 = 0)
    (hw : ∀ y ∈ Set.Ioo (0:ℝ) 1, |W y| ≤ m)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : |K x| ≤ m/8 := by
  obtain ⟨y,hy,ey⟩ := divided g le_rfl le_rfl (by norm_num) h0 h1 x hx
  rw [ey,abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
    sub_zero,abs_of_nonneg hx.1,abs_of_nonpos (by linarith [hx.2] : x-1 ≤ 0)]
  have z : x * -(x-1) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
  linarith [mul_le_mul_of_nonneg_left z (abs_nonneg (W y)),hw y hy]

theorem green {K D W : ℝ → ℝ} (g : Cell K D W) {m : ℝ}
    (h0 : K 0 = 0) (h1 : K 1 = 0)
    (hw : ∀ y ∈ Set.Ioo (0:ℝ) 1, |W y| ≤ m) :
    normCell K 0 0 ≤ m/8 := by
  rw [zero_line]
  have h : (∫ x in (0:ℝ)..1, |K x|) ≤ ∫ _x in (0:ℝ)..1, m/8 :=
    intervalIntegral.integral_mono_on (by norm_num) (g.cont.abs.intervalIntegrable _ _)
      intervalIntegrable_const (green_point g h0 h1 hw)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] using h

theorem difference {F G H K D W : ℝ → ℝ} (f : Cell F G H) (g : Cell K D W) :
    Cell (fun x => F x-K x) (fun x => G x-D x) (fun x => H x-W x) :=
  ⟨f.cont.sub g.cont,f.slope.sub g.slope,fun t ht => (f.first t ht).sub (g.first t ht),
    fun t ht => (f.second t ht).sub (g.second t ht)⟩

theorem fast {F G H K D W : ℝ → ℝ} (f : Cell F G H) (g : Cell K D W)
    {m : ℝ} (h0 : F 0 = K 0) (h1 : F 1 = K 1)
    (hw : ∀ y ∈ Set.Ioo (0:ℝ) 1, |H y-W y| ≤ m) :
    normCell (fun x => F x-K x) 0 0 ≤ m/8 :=
  green (difference f g) (sub_eq_zero.mpr h0) (sub_eq_zero.mpr h1) hw

#print axioms green_point
#print axioms green
#print axioms difference
#print axioms fast
end
end Periodic.Local
