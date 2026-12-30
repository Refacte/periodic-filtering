import LogStrip
import Mathlib.Analysis.Calculus.Deriv.MeanValue
namespace Periodic.UpperTurn
noncomputable section
open LogStrip Set
set_option maxHeartbeats 2200000

/-- Secant along the straight line between the two pairs of roots. -/
theorem roots {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hb : d < b) (step : a^2-c^2 < b^2-d^2)
    (H U V : ℝ → ℝ) (inc : H 0 < H 1)
    (cont : ContinuousOn H (Icc 0 1))
    (diff : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt H (U x*(b-a)+V x*(d-c)) x)
    (cone : ∀ x ∈ Ioo (0:ℝ) 1, 0 < U x ∧ U x ≤ V x) :
    a+c < b+d := by
  obtain ⟨x,hx,k⟩ := exists_hasDerivAt_eq_slope H
    (fun x => U x*(b-a)+V x*(d-c)) (by norm_num : (0:ℝ)<1) cont diff
  obtain ⟨u,v⟩ := cone x hx
  simp only [sub_zero,div_one] at k
  by_contra! bad
  have dc : d < c := by
    by_contra! h
    have ab : b ≤ a := by linarith
    linarith [pow_le_pow_left₀ hc.le h 2,pow_le_pow_left₀ (hd.trans hb).le ab 2]
  linarith [mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr dc.le),
    mul_nonneg u.le (sub_nonneg.mpr bad)]

theorem firstLog {a b c d p q A B : ℝ} (ca : c < a) (db : d < b)
    (hc : 0 < c) (hd : 0 < d) (pa : p = a^2-c^2) (qb : q = b^2-d^2)
    (aa : A = (a-c)*(2-a-c)) (bb : B = (b-d)*(2-b-d))
    (hA : 0 < A) (ab : A ≤ B) (ord : a+c ≤ b+d) :
    gap A B ≤ gap p q := by
  have p0 : 0 < p := by nlinarith
  have q0 : 0 < q := by nlinarith
  have hB := hA.trans_le ab
  have key : B*p ≤ A*q := by
    rw [pa,qb,aa,bb]
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ca.le)
      (sub_nonneg.mpr db.le)) (sub_nonneg.mpr ord)]
  have t := Real.log_le_log (mul_pos hB p0) key
  rw [Real.log_mul hB.ne' p0.ne',Real.log_mul hA.ne' q0.ne'] at t
  unfold gap
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hA ab))]
  linarith [neg_le_abs (Real.log p-Real.log q)]

/-- Cauchy on log moments parametrized by the common even height.
The lower endpoint may be the zero crossing. -/
theorem secondLog {z w K : ℝ} (A G u v : ℝ → ℝ) (step : z < w)
    (a : 0 < A z) (ab : A z ≤ A w)
    (ac : ContinuousOn (fun x => Real.log (A x)) (Icc z w))
    (gc : ContinuousOn (fun x => Real.log (G x)) (Icc z w))
    (ad : ∀ x ∈ Ioo z w, HasDerivAt (fun t => Real.log (A t)) (u x) x)
    (gd : ∀ x ∈ Ioo z w, HasDerivAt (fun t => Real.log (G t)) (v x) x)
    (localBound : ∀ x ∈ Ioo z w, 0 < u x ∧ 0 ≤ v x ∧ v x ≤ K * u x) :
    gap (G z) (G w) ≤ K * gap (A z) (A w) := by
  obtain ⟨x,hx,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => Real.log (A t)) u step ac ad (fun t => Real.log (G t)) v gc gd
  obtain ⟨u0,v0,bound⟩ := localBound x hx
  have h := Real.log_le_log a ab
  have g : Real.log (G z) ≤ Real.log (G w) := by
    apply le_of_mul_le_mul_right _ u0
    linarith [mul_nonneg (sub_nonneg.mpr h) v0]
  unfold gap
  rw [abs_of_nonpos (sub_nonpos.mpr g),abs_of_nonpos (sub_nonpos.mpr h)]
  apply le_of_mul_le_mul_right _ u0
  linarith [mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr h)]

#print axioms roots
#print axioms firstLog
#print axioms secondLog
end
end Periodic.UpperTurn
