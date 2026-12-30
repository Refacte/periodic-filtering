import FiniteDual
import Mathlib.Analysis.Convex.Deriv
namespace Periodic.Bowl
noncomputable section
open Set
set_option maxHeartbeats 1300000
variable {D : ℝ} {f : ℝ → ℝ}

theorem cell (hf : Differentiable ℝ f) (hl : LipschitzWith 1 (deriv f))
    {x y A : ℝ} (hy : x ≤ y) (hu : y ≤ x+1) (ha : f x ≤ A) (hb : f (x+1) ≤ A) :
    f y ≤ A + (y-x)*(x+1-y)/2 := by
  let F := fun t : ℝ => f t + t^2/2
  have hd (t : ℝ) : HasDerivAt F (deriv f t + t) t := by
    convert (hf t).hasDerivAt.add (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    ring
  have hc : Differentiable ℝ F := fun t => (hd t).differentiableAt
  have h : ConvexOn ℝ univ F := by
    apply MonotoneOn.convexOn_of_deriv convex_univ hc.continuous.continuousOn hc.differentiableOn
    intro a _ b _ hab
    rw [(hd a).deriv,(hd b).deriv]
    have v := hl.dist_le_mul a b
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_of_nonpos (sub_nonpos.mpr hab)] at v
    linarith [(le_abs_self _).trans v]
  have v := h.2 (mem_univ x) (mem_univ (x+1)) (sub_nonneg.mpr hu)
    (sub_nonneg.mpr hy) (by ring)
  simp only [smul_eq_mul,show (x+1-y)*x+(y-x)*(x+1)=y by ring,F] at v
  linarith only [v,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hy)]

theorem upper (hf : Differentiable ℝ f) (hl : LipschitzWith 1 (deriv f))
    {n : ℕ} {A y : ℝ} (hn : (n:ℝ) ≤ y) (ha : ∀ j : ℕ, n ≤ j → f j ≤ A) :
    f y ≤ A+1/8 := by
  have hy := (Nat.cast_nonneg n).trans hn
  have hz := Nat.le_floor hn
  have e : f ((⌊y⌋₊:ℝ)+1) ≤ A := by
    simpa using ha (⌊y⌋₊+1) (by omega)
  have hc := cell hf hl (Nat.floor_le hy) (Nat.lt_floor_add_one y).le (ha _ hz) e
  linarith only [hc,sq_nonneg (y-(⌊y⌋₊:ℝ)-1/2)]

theorem lower (hf : Differentiable ℝ f) (hl : LipschitzWith 1 (deriv f))
    {n : ℕ} {A y : ℝ} (hn : (n:ℝ) ≤ y) (ha : ∀ j : ℕ, n ≤ j → A ≤ f j) :
    A-1/8 ≤ f y := by
  have hd : LipschitzWith 1 (deriv (-f)) := by
    rw [show deriv (-f) = -deriv f from funext fun x => deriv.neg]
    exact hl.neg
  have v := upper hf.neg hd hn (A:=-A) (fun j hj => neg_le_neg (ha j hj))
  change -f y ≤ _ at v
  linarith

def admissible (D : ℝ) (f : ℝ → ℝ) :=
  Differentiable ℝ f ∧ LipschitzWith 1 (deriv f) ∧ ∀ j : ℕ, -D ≤ f j ∧ f j ≤ 0

theorem envelope (hf : admissible D f) {y : ℝ} (hy : 0 ≤ y) :
    -D-1/8 ≤ f y ∧ f y ≤ 1/8 := by
  have h : ((0:ℕ):ℝ) ≤ y := by simpa using hy
  exact ⟨lower hf.1 hf.2.1 h (fun j _ => (hf.2.2 j).1),
    by simpa using upper hf.1 hf.2.1 h (A:=0) (fun j _ => (hf.2.2 j).2)⟩

#print axioms cell
#print axioms upper
#print axioms lower
#print axioms envelope
end
end Periodic.Bowl
