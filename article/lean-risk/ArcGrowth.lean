import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Periodic.ArcGrowth
noncomputable section
set_option maxHeartbeats 1900000

/-- The input errors x and r are the actual arcs minus the reference arcs.
The next errors are y and s, respectively. Bounds at step zero use the
narrower initial box. These are scalar hypotheses on a single step. -/
def Step (ℓ : ℝ) (j : ℕ) (x r y s : ℝ) : Prop :=
  ∃ u v w C G H f : ℝ,
    (0 ≤ u ∧ u ≤ 0.470) ∧ (0 ≤ v ∧ v ≤ 1.154) ∧ (0 ≤ w ∧ w ≤ 0.385) ∧
    1.27 ≤ C ∧ (0 < G ∧ G ≤ 0.551) ∧ |H| ≤ 0.141 ∧
    (0 ≤ f ∧ f ≤ 0.271*ℓ) ∧ (j=0 → 1.32 ≤ C ∧ f ≤ 0.135*ℓ) ∧
    s = -u*r-v*x-w*y ∧ C*x+G*y = H*r-f

variable {ℓ u v w H x r y s : ℝ} {j : ℕ}

/-- Exact subtraction in terms of current and next arcs; reference arcs
use capital letters. The factors u,v,w are specified after clearing
their common positive denominator. -/
theorem subtract {t e a b T E A B k : ℝ}
    (ha : (1-a)^2=t^2+2*e-e^2+b^2) (hA : (1-A)^2=T^2+2*E-E^2+B^2)
    (hb : a*(1-b)=k*e*(1-t)) (hB : A*(1-B)=E*(1-T))
    (hj : 0 < 2-a-A) (hu : (2-a-A)*u=t+T) (hv : (2-a-A)*v=2-e-E)
    (hw : (2-a-A)*w=b+B) :
    a-A = -u*(t-T)-v*(e-E)-w*(b-B) ∧
    (1-t+(1-b)*v)*(e-E)+(A+(1-b)*w)*(b-B) =
      (E-(1-b)*u)*(t-T)-e*(1-t)*(k-1) := by
  have eq : a-A = -u*(t-T)-v*(e-E)-w*(b-B) := by
    apply mul_left_cancel₀ hj.ne'
    linarith only [ha,hA,congrArg (fun z => z*(t-T)) hu,congrArg (fun z => z*(e-E)) hv,
      congrArg (fun z => z*(b-B)) hw]
  exact ⟨eq,by linarith only [hb,hB,congrArg (fun z => z*(1-b)) eq]⟩

theorem product {M B : ℝ} (hh : |H| ≤ M) (hr : |r| ≤ B) : |H*r| ≤ M*B := by
  rw [abs_mul]
  exact mul_le_mul hh hr (abs_nonneg _) ((abs_nonneg _).trans hh)

/-- Cancellation of v*x against w*y is necessary here. -/
theorem propagate (hu : 0 ≤ u ∧ u ≤ 0.470)
    (hv : 0 ≤ v ∧ v ≤ 1.154) (hw : 0 ≤ w ∧ w ≤ 0.385)
    (he : s = -u*r-v*x-w*y) (hr : |r| ≤ 1.50*|x|)
    (hy : 1.26*|x| ≤ |y|) (hs : (x ≤ 0 ∧ 0 ≤ y) ∨ (0 ≤ x ∧ y ≤ 0)) :
    |s| ≤ 1.50*|y| := by
  have ur := product ((abs_of_nonneg hu.1).trans_le hu.2) hr
  have vx := product ((abs_of_nonneg hv.1).trans_le hv.2) (le_refl |x|)
  have wy := product ((abs_of_nonneg hw.1).trans_le hw.2) (le_refl |y|)
  have a : |u*r| + |v*x| ≤ 1.50*|y| := by linarith only [ur,vx,hy,abs_nonneg x]
  have b : |u*r| + |w*y| ≤ 1.50*|y| := by linarith only [ur,wy,hy,abs_nonneg x]
  rw [he,neg_mul,abs_le]
  have au := le_abs_self (u*r)
  have bu := neg_le_abs (u*r)
  have av := le_abs_self (v*x)
  have bv := neg_le_abs (v*x)
  have aw := le_abs_self (w*y)
  have bw := neg_le_abs (w*y)
  rcases hs with h|h
  · have v₀ := mul_nonpos_of_nonneg_of_nonpos hv.1 h.1
    have w₀ := mul_nonneg hw.1 h.2
    constructor <;> linarith only [a,b,v₀,w₀,au,bu,av,bv,aw,bw]
  · have v₀ := mul_nonneg hv.1 h.1
    have w₀ := mul_nonpos_of_nonneg_of_nonpos hw.1 h.2
    constructor <;> linarith only [a,b,v₀,w₀,au,bu,av,bv,aw,bw]

theorem initial (g : Step ℓ 0 x r y s) (hl : 0 ≤ ℓ) (hx : 0.30*ℓ < -x)
    (hr : |r| ≤ 0.43*(-x)) : 1.40*(-x) < y ∧ |s| ≤ 1.50*y := by
  obtain ⟨u,v,w,C,G,H,f,hu,hv,hw,_,hg,hh,_,h₀,he,eq⟩ := g
  obtain ⟨hc,hf⟩ := h₀ rfl
  have hp : 0 < -x := by linarith
  have hy : 1.40*(-x) < y := by
    by_contra! bad
    linarith only [eq,hf,hx,hp,(abs_le.mp (product hh hr)).1,
      mul_le_mul_of_nonneg_right hc hp.le,mul_le_mul_of_nonneg_left bad hg.1.le,
      mul_le_mul_of_nonneg_right hg.2 hp.le]
  refine ⟨hy,?_⟩
  have hn : x ≤ 0 := by linarith
  have ht : 0 ≤ y := by linarith
  rw [← abs_of_nonneg ht]
  exact propagate hu hv hw he (by rw [abs_of_nonpos hn];linarith)
    (by rw [abs_of_nonpos hn,abs_of_nonneg ht];linarith) (Or.inl ⟨hn,ht⟩)

theorem positive (g : Step ℓ j x r y s) (hx : 0 < x) (hr : |r| ≤ 1.50*x) :
    1.90*x < -y ∧ |s| ≤ 1.50*(-y) := by
  obtain ⟨u,v,w,C,G,H,f,hu,hv,hw,hc,hg,hh,hf,_,he,eq⟩ := g
  have hy : 1.90*x < -y := by
    by_contra! bad
    linarith only [eq,hf.1,hx,(abs_le.mp (product hh hr)).2,
      mul_le_mul_of_nonneg_right hc hx.le,mul_le_mul_of_nonneg_left bad hg.1.le,
      mul_le_mul_of_nonneg_right hg.2 hx.le]
  refine ⟨hy,?_⟩
  have ht : y ≤ 0 := by linarith
  rw [← abs_of_nonpos ht]
  exact propagate hu hv hw he (by rwa [abs_of_pos hx])
    (by rw [abs_of_pos hx,abs_of_nonpos ht];linarith) (Or.inr ⟨hx.le,ht⟩)

theorem negative (g : Step ℓ j x r y s) (hl : 0 ≤ ℓ) (hx : 0.79*ℓ < -x)
    (hr : |r| ≤ 1.50*(-x)) : 1.26*(-x) < y ∧ |s| ≤ 1.50*y := by
  obtain ⟨u,v,w,C,G,H,f,hu,hv,hw,hc,hg,hh,hf,_,he,eq⟩ := g
  have hp : 0 < -x := by linarith
  have hy : 1.26*(-x) < y := by
    by_contra! bad
    linarith only [eq,hf.2,hx,hp,(abs_le.mp (product hh hr)).1,
      mul_le_mul_of_nonneg_right hc hp.le,mul_le_mul_of_nonneg_left bad hg.1.le,
      mul_le_mul_of_nonneg_right hg.2 hp.le]
  refine ⟨hy,?_⟩
  have hn : x ≤ 0 := by linarith
  have ht : 0 ≤ y := by linarith
  rw [← abs_of_nonneg ht]
  exact propagate hu hv hw he (by rwa [abs_of_nonpos hn])
    (by rw [abs_of_nonpos hn,abs_of_nonneg ht];linarith) (Or.inl ⟨hn,ht⟩)

variable {e t : ℕ → ℝ} {N : ℕ}

/-- An obstruction on a finite prefix, with no floor convention or
division by the decline. The case ℓ = 0 is included. -/
theorem finite (hl : 0 ≤ ℓ) (hx : 0.30*ℓ < -e 0) (hr : |t 0| ≤ 0.43*(-e 0))
    (hs : ∀ j ≤ 2*N, (j:ℝ)*ℓ ≤ 0.20 →
      Step ℓ j (e j) (t j) (e (j+1)) (t (j+1)) ∧ e (j+1) ≤ 0.025) :
    2^N * (1.40*(-e 0)) < 0.025 ∧ ((N:ℝ)+1) * (1.40*(-e 0)) < 0.025 := by
  let a := 1.40*(-e 0)
  have h₁ : 0.42*ℓ < a := by unfold a; linarith
  have h₂ : 0 < a := by linarith
  have ind (k : ℕ) (hk : k ≤ N) :
      2^k * a < e (2*k+1) ∧ ((k:ℝ)+1)*a < e (2*k+1) ∧
      e (2*k+1) ≤ 0.025 ∧ |t (2*k+1)| ≤ 1.50 * e (2*k+1) := by
    induction k with
    | zero =>
      obtain ⟨g,b⟩ := hs 0 (by omega) (by norm_num)
      obtain ⟨p,q⟩ := initial g hl hx hr
      simpa only [Nat.cast_zero,zero_add,mul_zero,pow_zero,one_mul] using
        (show a < e 1 ∧ a < e 1 ∧ e 1 ≤ 0.025 ∧ |t 1| ≤ 1.50*e 1 from ⟨p,p,b,q⟩)
    | succ k ih =>
      obtain ⟨hp,hk',hb,hq⟩ := ih (by omega)
      have hm : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
      have ha : a < e (2*k+1) := by linarith only [hk',mul_nonneg hm h₂.le]
      have hj : ((2*(k+1):ℕ):ℝ)*ℓ ≤ 0.20 := by
        push_cast
        linarith only [hk',hb,mul_lt_mul_of_pos_left h₁ (show 0 < (k:ℝ)+1 by linarith)]
      have hj' : ((2*k+1:ℕ):ℝ)*ℓ ≤ 0.20 := by
        push_cast at hj ⊢
        linarith only [hj,hl]
      obtain ⟨h₃,h₄⟩ := positive (hs (2*k+1) (by omega) hj').1 (h₂.trans ha) hq
      rw [show 2*k+1+1 = 2*(k+1) by omega] at h₃ h₄
      obtain ⟨g,b⟩ := hs (2*(k+1)) (by omega) hj
      obtain ⟨h₅,h₆⟩ := negative g hl (by linarith only [h₃,h₁,ha,hl]) h₄
      refine ⟨?_,?_,b,h₆⟩
      · rw [pow_succ]
        linarith only [hp,h₃,h₅,ha,h₂]
      · push_cast
        linarith only [hk',h₃,h₅,ha,h₂]
  obtain ⟨f,g,b,_⟩ := ind N le_rfl
  exact ⟨f.trans_le b,g.trans_le b⟩

theorem obstruction (hl : 0 ≤ ℓ) (hx : 0.30*ℓ < -e 0) (hr : |t 0| ≤ 0.43*(-e 0))
    (hs : ∀ j : ℕ, (j:ℝ)*ℓ ≤ 0.20 →
      Step ℓ j (e j) (t j) (e (j+1)) (t (j+1)) ∧ e (j+1) ≤ 0.025) : False := by
  have ha : 0 < 1.40*(-e 0) := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (0.025/(1.40*(-e 0)))
  rw [div_lt_iff₀ ha] at hn
  have b := (finite (N:=n) hl hx hr (fun j _ => hs j)).2
  linarith

#print axioms subtract
#print axioms product
#print axioms propagate
#print axioms initial
#print axioms positive
#print axioms negative
#print axioms finite
#print axioms obstruction
end
end Periodic.ArcGrowth
