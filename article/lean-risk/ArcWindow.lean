import ArcContact

namespace Periodic.ArcWindow
noncomputable section
open ArcDensity ArcContact ArcRatio
set_option maxHeartbeats 2200000

variable {q x z t e : ℕ → ℝ} {ℓ : ℝ} {j : ℕ}

theorem narrow (h : Shape q ℓ) (w : Contact q x z t e) (hj : (j:ℝ)*ℓ ≤ 0.30) :
    e j < 0.27 :=
  gentle w (persist h (j:=j+1) (by push_cast; linarith only [hj,h.small])).le

theorem positive (h : Shape q ℓ) (w : Contact q x z t e)
    (ha : 0 < x 0) (hb : 0 < x 1) (hj : (j:ℝ)*ℓ ≤ 0.35) : 0 < x j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => exact ha
    | 1 => exact hb
    | i+2 =>
      push_cast at hj
      have hi : (i:ℝ)*ℓ ≤ 0.35 := by linarith only [hj,nonnegative h]
      have hl := ih i (by omega) hi
      have hr := ih (i+1) (by omega) (by push_cast; linarith only [hj,nonnegative h])
      by_contra! hn
      have ht := lower w hn
      have he : e (i+1) = 0 := le_antisymm
        (le_of_not_gt (fun v => not_lt_of_ge hn ((w.sign (i+1)).mp v))) (w.right _).1
      have hc : 0.94 < t (i+1) := by
        by_contra! hw
        linarith only [ht,pow_le_pow_left₀ (w.left _).1 hw 2,
          pow_le_pow_left₀ (w.right _).1 (universal w (i+2)).le 2]
      have l := w.lowerL (i+1) hr
      rw [he] at l
      have m := w.upperR i hl.le hr
      have b := universal w i
      have a := mul_nonneg (mul_nonneg (h.positive i).le (w.right i).1) (w.left i).1
      linarith only [l,m,a,mul_lt_mul_of_pos_left b (h.positive i),
        mul_lt_mul_of_pos_left hc (h.positive (i+2)),persist h hi,h.positive i]

/-- Adjacent secant inequalities at positive triples. -/
def Secants (q x t e : ℕ → ℝ) : Prop :=
  ∀ j, 0 < x j → 0 < x (j+1) → 0 < x (j+2) →
    t (j+1)*(1-e (j+1))*(3-loss q j*(4+t (j+1)-e (j+1))) ≤
      e j*(1-t j)*(3-loss q j*(2+t j-e j))

theorem localStep (h : Shape q ℓ) (w : Contact q x z t e) (s : Secants q x t e)
    (ha : 0 < x 0) (hb : 0 < x 1) (hj : (j:ℝ)*ℓ ≤ 0.25) :
    Local (loss q j) (t j) (e j) (t (j+1)) (e (j+1)) := by
  have hj₀ : (j:ℝ)*ℓ ≤ 0.30 := by linarith only [hj]
  have hj₁ : ((j+1:ℕ):ℝ)*ℓ ≤ 0.30 := by push_cast;linarith only [hj,h.small]
  have u := positive h w ha hb (j:=j) (by linarith only [hj])
  have v := positive h w ha hb (j:=j+1) (by linarith only [hj₁])
  have y := positive h w ha hb (j:=j+2) (by push_cast;linarith only [hj,h.small])
  have hr := lossBound h hj₀
  refine ⟨(w.left j).1,(w.left j).2,(w.right j).1,(narrow h w hj₀).le,
    (w.left (j+1)).1,(w.left (j+1)).2,(w.right (j+1)).1,(narrow h w hj₁).le,
    hr.1,hr.2,adjacent w v y.le,s j u v y,?_⟩
  have b := w.balance j
  rw [w.block _ u.le,w.block _ v.le,w.block _ y.le] at b
  unfold SixArcs.h at b
  linarith only [b]

theorem initialArcs (h : Shape q ℓ) (w : Contact q x z t e) (s : Secants q x t e)
    (ha : 0 < x 0) (hb : 0 < x 1) (h₀ : 0.30 ≤ t 0 ∧ t 0 ≤ 0.325)
    (hj : (j:ℝ)*ℓ ≤ 0.25) : 0.11 ≤ t j ∧ t j ≤ 0.365 := by
  induction j with
  | zero => constructor <;> linarith only [h₀.1,h₀.2]
  | succ i ih =>
    push_cast at hj
    have hi : (i:ℝ)*ℓ ≤ 0.25 := by linarith only [hj,nonnegative h]
    have m := (advance (localStep h w s ha hb hi) (ih hi)).2
    exact ⟨m.1.le,m.2.le⟩

#print axioms narrow
#print axioms positive
#print axioms localStep
#print axioms initialArcs
end
end Periodic.ArcWindow
