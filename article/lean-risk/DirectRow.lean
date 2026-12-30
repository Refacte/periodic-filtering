import DirectRoot
import PeakRecord
import ShapeInt

namespace Periodic.DirectRow
noncomputable section
open Set Physical PoleLoss
set_option maxHeartbeats 2900000

/-- Physical unit cells. The two-signed contact geometry, the local
balance and the terminal cap are inputs from the optimizer. No
numerical root or first-moment inequalities are assumed here. -/
structure Row (p : Cells) (x d t e : Seq) : Prop where
  cont : ∀ i, Continuous (p i)
  pos : ∀ i, ∀ u ∈ Icc (0:ℝ) 1, 0 < p i u
  mono : ∀ i, AntitoneOn (p i) (Icc 0 1)
  join : ∀ i, p i 1 = p (i+1) 0
  arcs : ∀ i, Arcs (t i) (e i)
  sep : ∀ i, t i < 1-e i
  init : ∀ i, 0 < t i ↔ 0 < x i
  term : ∀ i, 0 < e i ↔ 0 < x (i+1)
  signs : ∀ i, 0 < x i ∨ 0 < x (i+1)
  rootL : ∀ i, 0 ≤ x i → kernel (p i) (x i) (x (i+1)) (t i) = 0
  rootR : ∀ i, 0 ≤ x (i+1) → kernel (p i) (x i) (x (i+1)) (1-e i) = 0
  middle : ∀ i, 1/2 < t i → 0 ≤ kernel (p i) (x i) (x (i+1)) (1/2)
  depth : ∀ i, 0 ≤ d i ∧ d i ≤ 0.0017
  zero : ∀ i, 0 < x i → d i = 0
  bal : ∀ i, right (t i) (e i)+left (t (i+1)) (e (i+1)) =
    1+2*d (i+1)-d i-d (i+2)
  tap : ∀ i, x i ≤ R (p i)+L (p (i+1))+2*x (i+1)-x (i+2)

variable {p : Cells} {x d t e : Seq} {q Q : ℝ} (w : Row p x d t e) (i : ℕ)
include w

theorem nonneg : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ p i u :=
  fun u h => (w.pos i u h).le

theorem initRoot (h : 0 < x i) : t i ∈ Ioo (0:ℝ) 1 :=
  ⟨(w.init i).mpr h, (w.sep i).trans_le (sub_le_self _ (w.arcs i).term)⟩

theorem termRoot (h : 0 < x (i+1)) : e i ∈ Ioo (0:ℝ) 1 :=
  ⟨(w.term i).mpr h, (w.arcs i).cap.trans_lt (by norm_num)⟩

theorem hatL (hq : p i 0 ≤ Q) : L (p i) ≤ Q/2 := by
  have c : Continuous (p i) := w.cont i
  have a : L (p i) ≤ ∫ u in (0:ℝ)..1, (1-u)*Q := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((show Continuous (fun u => (1-u)*p i u) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun u : ℝ => (1-u)*Q) by fun_prop).intervalIntegrable _ _)
    intro u hu
    exact mul_le_mul_of_nonneg_left
      ((w.mono i (left_mem_Icc.mpr zero_le_one) hu hu.1).trans hq) (sub_nonneg.mpr hu.2)
  rw [intervalIntegral.integral_mul_const,ShapeInt.weights.1] at a
  linarith only [a]

theorem hatR : p i 1/2 ≤ R (p i) := by
  have c : Continuous (p i) := w.cont i
  have a : (∫ u in (0:ℝ)..1, u*p i 1) ≤ R (p i) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((show Continuous (fun u : ℝ => u*p i 1) by fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun u => u*p i u) by fun_prop).intervalIntegrable _ _)
    intro u hu
    exact mul_le_mul_of_nonneg_left
      (w.mono i hu (right_mem_Icc.mpr zero_le_one) hu.2) hu.1
  rw [intervalIntegral.integral_mul_const,ShapeInt.weights.2] at a
  linarith only [a]

theorem mass : 0 < R (p i) :=
  (div_pos (w.pos i 1 (right_mem_Icc.mpr zero_le_one)) (by norm_num : (0:ℝ)<2)).trans_le
    (hatR w i)

theorem high : x i ≤ R (p i)+p i 1/2 ∧ x i ≤ 2*R (p i) := by
  suffices h : x i ≤ R (p i)+p i 1/2 from ⟨h, by linarith only [h,hatR w i]⟩
  have a := hatL w (i+1) (w.join i).symm.le
  rcases le_or_gt 0 (x (i+1)) with b|b
  · have u : x i ≤ R (p i) := by
      rcases w.signs i with g|g
      · exact DirectRoot.endpoint (w.cont i) (nonneg w i)
          (initRoot w i g) b (w.rootL i g.le)
      have z := termRoot w i g
      exact DirectRoot.endpoint (w.cont i) (nonneg w i)
        ⟨sub_pos.mpr z.2,sub_lt_self _ z.1⟩ b (w.rootR i b)
    linarith only [u,w.pos i 1 (right_mem_Icc.mpr zero_le_one)]
  have g := (w.signs (i+1)).resolve_left (not_lt.mpr b.le)
  linarith only [w.tap i,a,b,g]

theorem bend (hq : ∀ u ∈ Ioo (0:ℝ) 1, q ≤ p i u) (ht : 0 < t i) :
    q*t i*(1-e i) ≤ 2*x i := by
  have g := (w.init i).mp ht
  have h₁ := w.rootL i g.le
  have a := w.arcs i
  rcases le_or_gt 0 (x (i+1)) with b|b
  · have r := ArcQuadratic.two (x:=2*x i) (y:=2*x (i+1)) (Q:=p i 0) (w.cont i)
      (fun u hu => ⟨hq u hu,w.mono i (left_mem_Icc.mpr zero_le_one)
        (Ioo_subset_Icc_self hu) hu.1.le⟩) a.init a.term (w.sep i)
      (by simpa using h₁) (by simpa using w.rootR i b)
    exact r.1.1
  have z := le_of_not_gt (fun he => b.not_gt ((w.term i).mp he))
  rw [le_antisymm z a.term,sub_zero,mul_one]
  exact ArcQuadratic.singleLeft (x:=2*x i) (y:=2*x (i+1)) (w.cont i)
    hq (initRoot w i g) (by linarith only [b]) (by simpa using h₁)

#print axioms nonneg
#print axioms initRoot
#print axioms termRoot
#print axioms hatL
#print axioms hatR
#print axioms mass
#print axioms high
#print axioms bend
end
end Periodic.DirectRow
