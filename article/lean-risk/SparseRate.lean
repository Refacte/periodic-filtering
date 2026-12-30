import SparsePass
namespace Periodic.SparseRate
open Finset SparsePass
noncomputable section
set_option maxHeartbeats 3000000
variable {d s : ℕ} {R ε η e : ℝ}
    {y r g : ℕ → Fin d → ℝ} {D : ℕ → ℝ}
    {Φ : (Fin d → ℝ) → ℝ}

theorem normalized {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : 2*(a/(2*b))*c ≤ d*a^2+b^2*(d*(4*(a/(2*b))^2+4*(a/(2*b))*a*ε))) :
    c/b^2 ≤ 2*d*a/b + 2*d*a*ε := by
  apply (div_le_iff₀ (by positivity : 0 < b^2)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(a/(2*b)))
  apply h.trans
  apply le_of_eq
  field_simp
  ring

theorem regret (hs : 0 < s) (hr : 0 < R)
    (run : Run (s^2) R (R/(2*s)) ε y r g)
    {z : Fin d → ℝ} (hz : ∀ i, |z i| ≤ R) :
    mean (s^2) (fun t => dot (r t) (y t)) ≤
    dot (avg (s^2) r) z + 2*d*R/s + 2*d*R*ε := by
  have t := accumulated run hr.le (by positivity) hz
  rw [Nat.cast_pow] at t
  have q := normalized hr (by positivity : 0 < (s:ℝ)) t
  rw [sum_sub_distrib,sub_div] at q
  rw [← pairing,mean,mean,Nat.cast_pow]
  linarith only [q]

theorem bound (hs : 0 < s) (hr : 0 < R)
    (run : Run (s^2) R (R/(2*s)) ε y r g)
    (cv : ConvexOn ℝ Set.univ Φ)
    (support : ∀ t < s^2, Φ (y t) ≤ D t + dot (r t) (y t) + e) :
    Φ (avg (s^2) y) ≤ mean (s^2) D - R*mass (avg (s^2) r) + 2*d*R/s + 2*d*R*ε + e := by
  have n : 0 < s^2 := by positivity
  have tt := regret hs hr run (face_box hr.le (avg (s^2) r))
  rw [opposite] at tt
  have j := jensen cv n y
  have nn : 0 < ((s^2:ℕ):ℝ) := by positivity
  have k := div_le_div_of_nonneg_right
    (sum_le_sum (s:=range (s^2)) (fun t h => support t (mem_range.mp h))) nn.le
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,add_div,
    add_div,mul_div_cancel_left₀ _ nn.ne'] at k
  unfold mean at j tt ⊢
  linarith only [j,tt,k]

/-- The exact projected method. The two scalar hypotheses are the intercept
bound for the interior point and the value guarantee before compression. -/
theorem exact_gap {U θ δ E F : ℝ} (hs : 0 < s) (hr : 0 < R)
    (run : Run (s^2) R (R/(2*s)) 0 y r r)
    (cv : ConvexOn ℝ Set.univ Φ)
    (support : ∀ t < s^2, Φ (y t) = D t + dot (r t) (y t))
    (hu : 0 ≤ U) (ht : 0 < θ) (cap : θ ≤ 1/2)
    (hd : 0 ≤ δ) (hm : δ ≤ mass (avg (s^2) r))
    (box : 6*U ≤ R*θ) (center : mean (s^2) D-E ≤ 2*U)
    (w : θ*mean (s^2) D+2*δ*E-4*δ*θ*U ≤ (θ+2*δ)*F) :
    Φ (avg (s^2) y) - F ≤ 2*d*R/s := by
  have p := bound (D:=D) (e:=0) hs hr run cv (fun t h => by rw [support t h,add_zero])
  have q := SparseReturn.cost hu hd ht cap box center w
  linarith only [p,q,mul_le_mul_of_nonneg_left hm hr.le]

theorem mix_cost {U θ δ ξ B E F : ℝ}
    (hu : 0 ≤ U) (ht : 0 < θ) (cap : θ ≤ 1/2) (hr : 0 < R)
    (hd : 0 ≤ δ) (hξ : 0 ≤ ξ) (box : 12*U ≤ R*θ)
    (center : B-E ≤ 2*U)
    (w : θ*B+4*(δ+ξ)*E-4*δ*θ*U ≤ (θ+4*(δ+ξ))*F) :
    B-F ≤ R*δ+2/3*R*ξ := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < θ+4*(δ+ξ))
  have t : 0 ≤ 4*(δ+ξ)*(R*δ+2/3*R*ξ) := by positivity
  linarith only [w, t, mul_le_mul_of_nonneg_left center (by positivity : 0 ≤ 4*(δ+ξ)),
    mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ 4*δ*U),
    mul_le_mul_of_nonneg_left box (by positivity : 0 ≤ δ+2/3*ξ),
    show 0 ≤ δ*U by positivity]

/-- The finite-budget comparison permits every update coordinate to have a
slope error. The residual in the repair always uses the true slope. -/
theorem inexact_gap {U θ δ ξ E F : ℝ} (hs : 0 < s) (hr : 0 < R) (hdim : 1 ≤ d)
    (run : Run (s^2) R (R/(2*s)) (1/(8*s)) y r g)
    (cv : ConvexOn ℝ Set.univ Φ)
    (support : ∀ t < s^2, Φ (y t) ≤ D t + dot (r t) (y t) + d*R/s)
    (hu : 0 ≤ U) (ht : 0 < θ) (cap : θ ≤ 1/2)
    (hd : 0 ≤ δ) (hm : δ ≤ mass (avg (s^2) r))
    (hx : 0 < ξ) (hξ : ξ ≤ 1/(s:ℝ))
    (box : 12*U ≤ R*θ) (center : mean (s^2) D-E ≤ 2*U)
    (w : θ*mean (s^2) D+4*(δ+ξ)*E-4*δ*θ*U ≤ (θ+4*(δ+ξ))*F) :
    Φ (avg (s^2) y) - F ≤ 47*d*R/(12*s) := by
  have p := bound hs hr run cv support
  have q := mix_cost hu ht cap hr hd hx.le box center w
  have j : 1 ≤ (d:ℝ) := by exact_mod_cast hdim
  have z : ξ ≤ (d:ℝ)/s := hξ.trans (div_le_div_of_nonneg_right j (by positivity))
  have t := mul_le_mul_of_nonneg_left z hr.le
  have u := mul_le_mul_of_nonneg_left hm hr.le
  rw [div_eq_mul_inv] at t
  simp only [div_eq_mul_inv,mul_inv_rev] at p ⊢
  norm_num at p ⊢
  linarith only [p,q,t,u]

#print axioms normalized
#print axioms regret
#print axioms bound
#print axioms exact_gap
#print axioms mix_cost
#print axioms inexact_gap
end
end Periodic.SparseRate
