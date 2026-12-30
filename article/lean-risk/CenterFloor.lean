import ClipChord
namespace Periodic.CenterFloor
noncomputable section
open Set ClipChord
set_option maxHeartbeats 2300000
variable {K D W : ℝ → ℝ} {P l r z : ℝ}

/-- A possibly degenerate interval. The empty case uses a cell minimum. -/
def Support (K : ℝ → ℝ) (l r : ℝ) := Arc K l r ∨
    (l = r ∧ l ∈ Icc (0:ℝ) 1 ∧ 0 ≤ K l ∧ ∀ t ∈ Icc (0:ℝ) 1, K l ≤ K t)

theorem emptySupport (c : Continuous K) (h : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ K t) :
    ∃ z, Support K z z := by
  obtain ⟨z,v,u⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) c.continuousOn
  exact ⟨z,Or.inr ⟨rfl,v,h z v,fun _ p => u p⟩⟩

theorem order (s : Support K l r) : 0 ≤ l ∧ l ≤ r ∧ r ≤ 1 := by
  rcases s with a|⟨rfl,a,_,_⟩
  · exact ⟨a.left,a.gap.le,a.right⟩
  · exact ⟨a.1,le_refl _,a.2⟩

/-- A boundary minimum is sufficient. No stationarity hypothesis at z. -/
theorem growth (c : Local.Cell K D W) (hp : 0 ≤ P)
    (bound : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t)
    (hz : z ∈ Icc (0:ℝ) 1) (pos : 0 ≤ K z)
    (lo : ∀ t ∈ Icc (0:ℝ) 1, K z ≤ K t)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    quad P z z t ≤ K t := by
  by_contra! h
  let q := quad P z z t
  have hq : 0 ≤ q := mul_nonneg (by positivity : 0 ≤ P/2) (mul_self_nonneg _)
  let w := (q-K t) / (2*(q+1))
  have hd : 0 < 2*(q+1) := by positivity
  have eq : w*(2*(q+1)) = q-K t := div_mul_cancel₀ _ hd.ne'
  have hw : 0 < w := div_pos (sub_pos.mpr h) hd
  have wa : 0 ≤ 1-w := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith [lo t ht]))
  have f := ClipChord.convex c bound z z
  have g := f.2 hz ht wa hw.le (by ring)
  have u := lo _ (f.1 hz ht wa hw.le (by ring))
  simp only [smul_eq_mul] at g u
  have knot : quad P z z z = 0 := by simp [quad]
  have shift : quad P z z ((1-w)*z+w*t) = w^2*q := by unfold q quad; ring
  rw [knot,shift] at g
  have j : 0 ≤ w*(K t-(1-w)*q) := by linarith only [u,g,mul_nonneg hw.le pos]
  have p := nonneg_of_mul_nonneg_right j hw
  linarith only [eq,p,hw,mul_nonneg hw.le hq]

theorem comparison (c : Local.Cell K D W) (hp : 0 ≤ P)
    (bound : ∀ t ∈ Ioo (0:ℝ) 1, P ≤ W t)
    (s : Support K l r) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |quad P l r t| ≤ |K t| := by
  rcases s with h|⟨rfl,z,p,q⟩
  · rw [quad,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ P/2)]
    exact ClipChord.comparison c bound h ht
  · rw [abs_of_nonneg (show 0 ≤ quad P l l t from
      mul_nonneg (by positivity : 0 ≤ P/2) (mul_self_nonneg _))]
    exact (growth c hp bound z p q t ht).trans (le_abs_self _)

#print axioms emptySupport
#print axioms order
#print axioms growth
#print axioms comparison
end
end Periodic.CenterFloor
