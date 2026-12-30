import SparseBasis
import SparseRate
namespace Periodic.SparseSharp
noncomputable section
open SparsePass SparseBasis
set_option maxHeartbeats 3400000

/-- Using |σ⁰| = 1−2θ instead of one eliminates a factor 1+θ. -/
theorem exact_loss {B E F U δ θ R : ℝ}
    (hd : 0 ≤ δ) (ht : 0 < θ) (hr : 0 < R)
    (box : kappa*U ≤ R*θ) (center : B-E ≤ 2*(1-θ)*U)
    (w : 2*θ*B+kappa*δ*E-2*θ*kappa*δ*U ≤ (2*θ+kappa*δ)*F) :
    (2*θ+kappa*δ)*(B-F) ≤ 2*θ*R*δ ∧ B-F ≤ R*δ := by
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  have p : (2*θ+kappa*δ)*(B-F) ≤ 2*θ*R*δ := by
    linarith only [w,mul_le_mul_of_nonneg_left center (by positivity : 0 ≤ kappa*δ),
      mul_le_mul_of_nonneg_left box hd]
  refine ⟨p,?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*θ+kappa*δ)
  linarith only [p,show 0 ≤ kappa*δ^2*R by positivity]

theorem strict_loss {B E F U δ θ R ξ : ℝ} (hu : 0 ≤ U)
    (hd : 0 ≤ δ) (ht : 0 < θ) (hr : 0 < R) (hx : 0 ≤ ξ)
    (box : 3*kappa*U ≤ R*θ) (center : B-E ≤ 2*(1-θ)*U)
    (w : θ*B+kappa*(δ+ξ)*E-θ*kappa*δ*U ≤ (θ+kappa*(δ+ξ))*F) :
    B-F ≤ R*δ+2/3*R*ξ := by
  have hk : 0 ≤ kappa := by unfold kappa; positivity
  apply le_of_mul_le_mul_left _ (by positivity : 0 < θ+kappa*(δ+ξ))
  have t : 0 ≤ kappa*(δ+ξ)*(R*δ+2/3*R*ξ) := by positivity
  linarith only [w,t,mul_le_mul_of_nonneg_left center (by positivity : 0 ≤ kappa*(δ+ξ)),
    mul_le_mul_of_nonneg_left box (by positivity : 0 ≤ δ+2/3*ξ),
    show 0 ≤ kappa*U*δ by positivity,
    show 0 ≤ kappa*θ*U*(δ+2*ξ) by positivity]

variable {d s : ℕ} {R : ℝ} {y r g : ℕ → Fin d → ℝ} {D : ℕ → ℝ}
    {Φ : (Fin d → ℝ) → ℝ}

theorem exact_rate {U θ δ E F : ℝ} (hs : 0 < s) (hr : 0 < R)
    (run : Run (s^2) R (R/(2*s)) 0 y r r)
    (cv : ConvexOn ℝ Set.univ Φ)
    (support : ∀ t < s^2, Φ (y t) = D t + dot (r t) (y t))
    (ht : 0 < θ) (hd : 0 ≤ δ) (hm : δ ≤ mass (avg (s^2) r))
    (box : kappa*U ≤ R*θ) (center : mean (s^2) D-E ≤ 2*(1-θ)*U)
    (w : 2*θ*mean (s^2) D+kappa*δ*E-2*θ*kappa*δ*U ≤ (2*θ+kappa*δ)*F) :
    Φ (avg (s^2) y) - F ≤ 2*d*R/s := by
  have p := SparseRate.bound (D:=D) (e:=0) hs hr run cv (fun t h => by rw [support t h,add_zero])
  have q := (exact_loss hd ht hr box center w).2
  linarith only [p,q,mul_le_mul_of_nonneg_left hm hr.le]

/-- The finite-budget comparison permits every update coordinate to have a
slope error. The residual in the repair always uses the true slope. -/
theorem inexact_rate {U θ δ ξ E F : ℝ} (hs : 0 < s) (hr : 0 < R) (hdim : 1 ≤ d)
    (run : Run (s^2) R (R/(2*s)) (1/(8*s)) y r g)
    (cv : ConvexOn ℝ Set.univ Φ)
    (support : ∀ t < s^2, Φ (y t) ≤ D t + dot (r t) (y t) + d*R/s)
    (hu : 0 ≤ U) (ht : 0 < θ) 
    (hd : 0 ≤ δ) (hm : δ ≤ mass (avg (s^2) r))
    (hx : 0 < ξ) (hξ : ξ ≤ 1/(s:ℝ))
    (box : 3*kappa*U ≤ R*θ) (center : mean (s^2) D-E ≤ 2*(1-θ)*U)
    (w : θ*mean (s^2) D+kappa*(δ+ξ)*E-θ*kappa*δ*U ≤ (θ+kappa*(δ+ξ))*F) :
    Φ (avg (s^2) y) - F ≤ 47*d*R/(12*s) := by
  have p := SparseRate.bound hs hr run cv support
  have q := strict_loss hu hd ht hr hx.le box center w
  have j : 1 ≤ (d:ℝ) := by exact_mod_cast hdim
  have z : ξ ≤ (d:ℝ)/s := hξ.trans (div_le_div_of_nonneg_right j (by positivity))
  have t := mul_le_mul_of_nonneg_left z hr.le
  have u := mul_le_mul_of_nonneg_left hm hr.le
  rw [div_eq_mul_inv] at t
  simp only [div_eq_mul_inv,mul_inv_rev] at p ⊢
  norm_num at p ⊢
  linarith only [p,q,t,u]

theorem strict_margin {u v t r δ θ ξ : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1-2*θ)
    (hr : |r| ≤ δ) (hs : 0 < θ) (hx : 0 < ξ) :
    |(θ*(u-r*wave kappa t)+kappa*(δ+ξ)*v)/(θ+kappa*(δ+ξ))| < 1 := by
  have hd := (abs_nonneg r).trans hr
  have hk : 0 < kappa := by unfold kappa; positivity
  rw [abs_div,abs_of_pos (show 0 < θ+kappa*(δ+ξ) by positivity)]
  apply (div_lt_iff₀ (by positivity : 0 < θ+kappa*(δ+ξ))).2
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul θ (u-r*wave kappa t),abs_mul (kappa*(δ+ξ)) v,abs_of_pos hs,
    abs_of_pos (show 0 < kappa*(δ+ξ) by positivity)]
  have e := abs_sub u (r*wave kappa t)
  rw [abs_mul,peak] at e
  have b := e.trans (add_le_add hu (mul_le_mul_of_nonneg_right hr hk.le))
  linarith only [mul_le_mul_of_nonneg_left b hs.le,
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ kappa*(δ+ξ)),
    show 0 < kappa*(δ+2*ξ)*θ by positivity]

#print axioms exact_loss
#print axioms strict_loss
#print axioms exact_rate
#print axioms inexact_rate
#print axioms strict_margin
end
end Periodic.SparseSharp
