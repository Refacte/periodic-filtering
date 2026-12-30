import ArcDensity
import ArcTerminal

namespace Periodic.ArcContact
noncomputable section
open ArcDensity SixArcs
set_option maxHeartbeats 2200000

variable {q x z t e : ℕ → ℝ} {ℓ : ℝ} {j : ℕ}

/-- Local information about the limiting kernel and signal. The knot heights
x are twice the physical heights divided by p(s), and q is normalized by p(s).
The last field uses just the maximum principle for a positive right moment. -/
structure Contact (q x z t e : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < q j
  left : ∀ j, 0 ≤ t j ∧ t j ≤ 1
  right : ∀ j, 0 ≤ e j ∧ e j ≤ 1
  sample : ∀ j, -0.0017 ≤ z j ∧ z j ≤ 0
  block : ∀ j, 0 ≤ x j → z j = 0
  sign : ∀ j, 0 < e j ↔ 0 < x (j+1)
  missing : ∀ j, x j ≤ 0 → t j = 0
  balance : ∀ j, t j^2+h (e j)+h (t (j+1))+e (j+1)^2 =
    1+z j+z (j+2)-2*z (j+1)
  isolated : ∀ j, x (j+1) ≤ 0 → z j = 0 ∧ z (j+2) = 0
  lowerL : ∀ j, 0 < x j → q (j+1)*t j*(1-e j) ≤ x j
  lowerR : ∀ j, 0 < x (j+1) → q (j+1)*e j*(1-t j) ≤ x (j+1)
  upperL : ∀ j, 0 < x j → 0 ≤ x (j+1) → x j ≤ q j*t j*(1-e j)
  upperR : ∀ j, 0 ≤ x j → 0 < x (j+1) → x (j+1) ≤ q j*e j*(1-t j)
  maximum : ∀ j, 0.5 < t j^2+h (e j) → x (j+1) ≤ q (j+1)/2

theorem upper (w : Contact q x z t e) (hx : 0 < x (j+1)) :
    t j^2+h (e j)+h (t (j+1))+e (j+1)^2 ≤ 1 := by
  linarith only [w.balance j,w.block _ hx.le,(w.sample j).2,(w.sample (j+2)).2]

theorem lower (w : Contact q x z t e) (hx : x (j+1) ≤ 0) :
    1 ≤ t j^2+e (j+1)^2 := by
  obtain ⟨a,b⟩ := w.isolated j hx
  have he : e j = 0 := le_antisymm (le_of_not_gt (fun v => not_lt_of_ge hx ((w.sign j).mp v))) (w.right j).1
  have m := w.balance j
  rw [he,w.missing _ hx,a,b] at m
  unfold h at m
  linarith only [m,(w.sample (j+1)).2]

theorem adjacent (w : Contact q x z t e) (hx : 0 < x (j+1)) (hy : 0 ≤ x (j+2)) :
    e j*(1-t j) ≤ t (j+1)*(1-e (j+1)) := by
  apply (mul_le_mul_iff_right₀ (w.pos (j+1))).mp
  linarith only [w.lowerR j hx,w.upperL (j+1) hx hy]

theorem exclude (w : Contact q x z t e) (he : 0.265 ≤ e j) : 0 ≤ x (j+2) := by
  by_contra! hy
  have hx := (w.sign j).mp (by linarith only [he])
  have hh := upper w hx
  have hv : h (e j)+h (t (j+1)) ≤ 1 := by
    linarith only [hh,sq_nonneg (t j),sq_nonneg (e (j+1))]
  have hg := crossing (hu:=w.left (j+1)) (he:=w.right j) he hv (lower w hy.le)
  have h₀ := (w.right (j+2)).1
  have h₁ := (w.right (j+2)).2
  have h₂ : 0.5 < e (j+2) := by
    by_contra! hw
    linarith only [hg,pow_le_pow_left₀ h₀ hw 2]
  have a := (w.sign (j+2)).mp (by linarith only [h₂])
  have b := w.maximum (j+2) (by
    unfold h
    linarith only [h₂,sq_nonneg (t (j+2)),mul_nonneg h₀ (sub_nonneg.mpr h₁)])
  have c := w.lowerR (j+2) a
  rw [w.missing _ hy.le] at c
  linarith only [b,c,mul_lt_mul_of_pos_left h₂ (w.pos (j+2+1))]

theorem universal (w : Contact q x z t e) (j : ℕ) : e j < 0.312 := by
  by_cases m : 0.265 ≤ e j
  · have hx := (w.sign j).mp (by linarith only [m])
    exact (junction (w.left j).2 (w.right j).2 (w.left (j+1)) (w.right (j+1)).1
      (adjacent w hx (exclude w m)) (upper w hx)).1
  · linarith only [m]

theorem terminalData {R : ℝ} (w : Contact q x z t e) (he : 0.265 ≤ e j)
    (hr : R*q (j+1) ≤ q (j+3)) :
    ArcTerminal.Data (t j) (e j) (t (j+1)) (e (j+1)) (t (j+2)) (e (j+2)) R := by
  have hx := (w.sign j).mp (by linarith only [he])
  have hy := exclude w he
  refine ⟨(w.left j).2,(w.right j).2,w.left (j+1),w.right (j+1),(w.left (j+2)).1,
    ⟨(w.right (j+2)).1,(universal w _).le⟩,adjacent w hx hy,upper w hx,?_,?_⟩
  · have hv := w.balance (j+1)
    rw [w.block _ hx.le,w.block _ hy] at hv
    unfold h at *
    linarith only [hv,(w.sample (j+3)).1]
  · apply (mul_le_mul_iff_right₀ (w.pos (j+1))).mp
    rcases hy.eq_or_lt with e₀|hy'
    · rw [w.missing _ e₀.ge]
      linarith only [mul_nonneg (w.pos (j+1)).le
        (mul_nonneg (w.right (j+1)).1 (sub_nonneg.mpr (w.left (j+1)).2))]
    have b := mul_le_mul_of_nonneg_right hr
      (mul_nonneg (w.left (j+2)).1 (sub_nonneg.mpr (w.right (j+2)).2))
    linarith only [b,w.lowerL (j+2) hy',w.upperR (j+1) hx.le hy']

theorem gentle (w : Contact q x z t e) (hr : 0.82*q (j+1) ≤ q (j+3)) :
    e j < 0.27 := by
  by_contra! hu
  exact ArcTerminal.gentle hu (terminalData w (by linarith only [hu]) hr)

theorem medium (w : Contact q x z t e) (hr : 0.60*q (j+1) ≤ q (j+3)) :
    e j < 0.28 := by
  by_contra! hu
  exact ArcTerminal.medium hu (terminalData w (by linarith only [hu]) hr)

#print axioms upper
#print axioms lower
#print axioms adjacent
#print axioms exclude
#print axioms universal
#print axioms terminalData
#print axioms gentle
#print axioms medium
end
end Periodic.ArcContact
