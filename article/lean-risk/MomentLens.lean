import LogScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Periodic.MomentLens
noncomputable section
set_option maxHeartbeats 2200000

/-- Shifted signed moments p=A+1/2 and q=B+1/2. -/
def feasible (p q : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ (p+q)^2 ≤ 4*p ∧ (p+q)^2 ≤ 4*q

def lo (p : ℝ) := (1 - Real.sqrt (1-p))^2
def hi (p : ℝ) := 2*Real.sqrt p-p

def arc (p q l r : ℝ) : Prop :=
  0 ≤ l ∧ l ≤ r ∧ r ≤ 1 ∧ p = 1-2*(r-l)+(r^2-l^2) ∧ q = 1-(r^2-l^2)

theorem swap {p q : ℝ} (h : feasible p q) : feasible q p := by
  rcases h with ⟨a,b,c,d,e,f⟩
  exact ⟨c,d,a,b,by linarith only [f],by linarith only [e]⟩

theorem lower {p q : ℝ} (h : feasible p q) : lo p ≤ q := by
  rcases h with ⟨_,b,_,d,_,f⟩
  have r : (2-p-q)^2 ≤ 4*(1-p) := by linarith only [f]
  have m : (2-p-q)/2 ≤ Real.sqrt (1-p) :=
    Real.le_sqrt_of_sq_le (by linarith only [r])
  unfold lo
  linarith only [m,Real.sq_sqrt (sub_nonneg.mpr b)]

theorem upper {p q : ℝ} (h : feasible p q) : q ≤ hi p := by
  have m : (p+q)/2 ≤ Real.sqrt p :=
    Real.le_sqrt_of_sq_le (by linarith only [h.2.2.2.2.1])
  unfold hi
  linarith

theorem bounds {p q : ℝ} (a : 0 ≤ p) (b : p ≤ 1)
    (low : lo p ≤ q) (high : q ≤ hi p) : feasible p q := by
  unfold lo at low
  unfold hi at high
  have u : 0 ≤ q := (sq_nonneg _).trans low
  have v : q ≤ 1 := by
    linarith only [sq_nonneg (1-Real.sqrt p),Real.sq_sqrt a,high]
  have f : (p+q)^2 ≤ (2*Real.sqrt p)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have g : (2-p-q)^2 ≤ (2*Real.sqrt (1-p))^2 :=
    pow_le_pow_left₀ (by linarith)
      (by linarith only [low,Real.sq_sqrt (sub_nonneg.mpr b)]) _
  exact ⟨a,b,u,v,by linarith only [f,Real.sq_sqrt a],
    by linarith only [g,Real.sq_sqrt (sub_nonneg.mpr b)]⟩

theorem diagonal {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) : feasible p p := by
  have w : (p+p)^2 ≤ 4*p := by nlinarith
  exact ⟨a,b,a,b,w,w⟩

/-- Exact realization, including a fully negative interval or an empty one. -/
theorem realize {p q : ℝ} (h : feasible p q) : ∃ l r, arc p q l r := by
  rcases h with ⟨a,b,c,d,e,f⟩
  by_cases u : p+q=2
  · refine ⟨0,0,?_,?_,?_,?_,?_⟩ <;> linarith
  let m := 1 - (p+q)/2
  have v : 0 < m := by unfold m; have t : p+q < 2 := lt_of_le_of_ne (by linarith) u; linarith
  let l := (1-q-m^2)/(2*m)
  have k : 2*m*l = 1-q-m^2 := by
    unfold l
    exact mul_div_cancel₀ _ (by positivity)
  have nonneg : 0 ≤ l := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*m by positivity)
    rw [k]
    unfold m
    linarith only [e]
  have last : l+m ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*m by positivity)
    linarith only [k,show 1-q+m^2 ≤ 2*m by unfold m; linarith only [f]]
  exact ⟨l,l+m,nonneg,by linarith,last,
    by linarith only [k,show m = 1-(p+q)/2 by rfl], by linarith only [k]⟩

theorem recover {p q l r : ℝ} (h : arc p q l r) : feasible p q := by
  rcases h with ⟨a,b,c,d,e⟩
  subst p; subst q
  have h1 := mul_nonneg a (sub_nonneg.mpr b)
  have h2 := mul_nonneg (sub_nonneg.mpr c) (sub_nonneg.mpr b)
  have h3 := mul_nonneg (show 0 ≤ 2-r-l by linarith) (sub_nonneg.mpr b)
  have h4 := mul_nonneg (show 0 ≤ r+l by linarith) (sub_nonneg.mpr b)
  have h5 := sq_nonneg (1-r+l)
  unfold feasible
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [h1,h2,h3,h4,h5]

#print axioms swap
#print axioms lower
#print axioms upper
#print axioms bounds
#print axioms diagonal
#print axioms realize
#print axioms recover
end
end Periodic.MomentLens
