import FourCells
import Dual

namespace Periodic.SpikeForce
noncomputable section
open Frame Set Physical Grid
set_option maxHeartbeats 2000000
variable {P : Physical.Cells} {N : ℕ} {q d : ℝ} {x z : Path}

theorem hats {p : ℝ → ℝ} (hp : Continuous p) (hu : ∀ t ∈ Ioo (0:ℝ) 1, p t ≤ q) :
    L p ≤ q/2 ∧ R p ≤ q/2 := by
  have hh (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : p t ≤ q :=
    closure_minimal (t:={x | p x ≤ q}) (s:=Ioo (0:ℝ) 1)
      (fun u hu' => hu u hu') (isClosed_le hp continuous_const)
      (by rwa [closure_Ioo zero_ne_one] : t ∈ closure (Ioo (0:ℝ) 1))
  constructor
  · have e : (∫ t in (0:ℝ)..1, (1-t)*p t) ≤ ∫ t in (0:ℝ)..1, (1-t)*q := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t ht
      exact mul_le_mul_of_nonneg_left (hh t ht) (sub_nonneg.mpr ht.2)
    rw [intervalIntegral.integral_mul_const,ShapeInt.weights.1] at e
    unfold L
    linarith
  · have e : (∫ t in (0:ℝ)..1, t*p t) ≤ ∫ t in (0:ℝ)..1, t*q := by
      apply intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t ht
      exact mul_le_mul_of_nonneg_left (hh t ht) ht.1
    rw [intervalIntegral.integral_mul_const,ShapeInt.weights.2] at e
    unfold R
    linarith

theorem bound (hn : 4 ≤ N) (hq : 0 < q)
    (hc : ∀ i < N, Continuous (P i)) (hp : ∀ i < N, ∀ t ∈ Ioo (0:ℝ) 1, 0 < P i t)
    (hu : ∀ i, 1 ≤ i → i < N → ∀ t ∈ Ioo (0:ℝ) 1, P i t ≤ q)
    (g : Stationary P N d x z) (hb : -(q/4) ≤ Frame.tap P N x 2) :
    x 1 ≤ 2*q := by
  by_contra! h
  have law := Dual.lawful hc hp x
  have h1 : 1 < N := by omega
  have h2 : 2 < N := by omega
  have ha : x 2 ≤ q/4 := by
    by_contra! e
    have hr : 0 < B P x (2-1) :=
      Tail.right_pos (hc 1 h1) hq (hu 1 le_rfl h1) e (show -x 2 ≤ x 1 by linarith)
    exact e.not_ge (Tail.limit g law hc hp h2 hq
      (fun j hj => hu j (by omega)) (by omega) hr)
  have hh := (abs_le.mp (Tail.maximum g law hc hp h2 hq
    (fun j hj => hu j (by omega)) 3 (by omega) (by omega))).1
  have h3 : 2*x 2 - x 3 ≤ 3*q/4 := by
    rw [neg_le] at hh
    rcases le_max_iff.mp hh with hh|hh
    · rw [le_abs] at hh
      rcases hh with hh|hh <;> linarith
    · linarith
  simp only [Frame.tap,if_pos h2,if_pos (show (0:ℕ) < 2 by omega)] at hb
  have hl := (hats (hc 2 h2) (hu 2 (by omega) h2)).1
  have hr := (hats (hc 1 h1) (hu 1 le_rfl h1)).2
  change -(q/4) ≤ L (P 2) + x 2 - x 3 + (R (P 1) + x 2 - x 1) at hb
  linarith

theorem last (hn : 4 ≤ N) (hq : 0 < q)
    (hc : ∀ i < N, Continuous (P i)) (hp : ∀ i < N, ∀ t ∈ Ioo (0:ℝ) 1, 0 < P i t)
    (hu : ∀ i, 1 ≤ i → i < N → ∀ t ∈ Ioo (0:ℝ) 1, P i t ≤ q)
    (g : Stationary P N d x z) (h : x 3 ≤ 0.026*q) (ha : 0.399 ≤ A P x 3) :
    x 4 ≤ q/4 := by
  have h3 : 3 < N := by omega
  have b := (abs_le.mp (Tail.maximum g (Dual.lawful hc hp x) hc hp h3 hq
    (fun j hj => hu j (by omega)) 4 (by omega) hn)).2
  by_contra! h4
  have hv : x 4 ≤ |x 3| := (le_max_iff.mp b).resolve_right h4.not_ge
  rw [le_abs] at hv
  rcases hv with hv|hv
  · linarith
  · have f : A P x 3 ≤ -1/4 := Tail.left_neg (hc 3 h3) (hp 3 h3)
      (show x 3 < 0 by linarith) hv
    linarith

theorem force (hn : 4 ≤ N) (hq : 0 < q)
    (hc : ∀ i < N, Continuous (P i)) (hp : ∀ i < N, ∀ t ∈ Ioo (0:ℝ) 1, 0 < P i t)
    (hu : ∀ i, 1 ≤ i → i < N → ∀ t ∈ Ioo (0:ℝ) 1, P i t ≤ q)
    (hl : ∀ t ∈ Ioo (0:ℝ) 1, 0.96*q ≤ P 3 t)
    (hw : ∀ u ≤ 2*q, kernel (P 0) 0 u (1-1/10000000) < 0)
    (hd : d ≤ 0.0000003) (g : Stationary P N d x z) : Frame.tap P N x 2 < -(q/4) := by
  by_contra! ht
  have h := bound hn hq hc hp hu g ht
  have h0 : B P x 0 ≤ -0.4999998 := by
    unfold B
    rw [g.ends.1]
    exact FourCells.first (hc 0 (by omega)) (hp 0 (by omega)) (hw _ h)
  have H1 : z 0 + z 2 - 2*z 1 = B P x 0 + A P x 1 := g.balance 1 (by omega) (by omega)
  have H2 : z 1 + z 3 - 2*z 2 = B P x 1 + A P x 2 := g.balance 2 (by omega) (by omega)
  have H3 : z 2 + z 4 - 2*z 3 = B P x 2 + A P x 3 := g.balance 3 (by omega) (by omega)
  have h1 : 0.4999992 ≤ A P x 1 := by
    linarith only [h0,H1,hd,(g.box 0 (by omega)).1,(g.box 2 (by omega)).1,(g.box 1 (by omega)).2]
  have h2 : -0.003*q ≤ x 2 ∧ 0.498 ≤ B P x 1 :=
    FourCells.second (hc 1 (by omega)) (hp 1 (by omega)) hq h h1
  have h3 : A P x 2 ≤ -0.4979 := by
    linarith only [h2.2,H2,hd,(g.box 1 (by omega)).2,(g.box 3 (by omega)).2,(g.box 2 (by omega)).1]
  have h4 : x 3 ≤ 0.026*q ∧ B P x 2 ≤ -0.40 :=
    FourCells.third (hc 2 (by omega)) (hu 2 (by omega) (by omega)) hq h2.1 h3
  have h5 : 0.399 ≤ A P x 3 := by
    linarith only [h4.2,H3,hd,(g.box 2 (by omega)).1,(g.box 4 hn).1,(g.box 3 (by omega)).2]
  have h6 := last hn hq hc hp hu g h4.1 h5
  have h7 : A P x 3 ≤ 0.326 := FourCells.fourth (hc 3 (by omega)) hl hq h4.1 h6
  linarith only [h5,h7]

#print axioms hats
#print axioms bound
#print axioms last
#print axioms force
end
end Periodic.SpikeForce

