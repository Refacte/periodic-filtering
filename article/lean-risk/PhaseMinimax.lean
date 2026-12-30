import PhaseUniform
namespace Periodic.PhaseMinimax
open Finset Real PhaseAngle PhaseGame PhaseCount PhaseTail PhaseUniform BiasMinimax
noncomputable section
set_option maxHeartbeats 2000000
variable {p q s : ℝ} {n m : ℕ} {u : ℕ → ℝ}

/-- The paper's length is n+2. The central range uses all n+1 edges.
For smaller bias, allow the two equivalent endpoint choices at a cutoff. -/
def window (n m : ℕ) (b : ℝ) :=
  (1/4 ≤ b ∧ m = n+1) ∨
  ∃ k : ℕ, (4:ℝ)^(2^k : ℕ) ≤ 1/b ∧ 1/b ≤ (4:ℝ)^(2^(k+1) : ℕ) ∧ m+2+k = n+1

theorem mirror (hc : chain n p q s u) : chain n q p s (fun i => -u (n+1-i)) := by
  refine ⟨by simp [hc.2.1],by simp [hc.1],?_,?_⟩
  · intro i hi
    have h := hc.2.2.1 (n-i) (by omega)
    dsimp only
    rw [show n+1-i = n-i+1 by omega,show n+1-(i+1) = n-i by omega]
    linarith only [h]
  · intro i hi
    obtain ⟨h,g,k⟩ := hc.2.2.2 (n-i) (by omega)
    dsimp only
    rw [show n+1-i = n-i+1 by omega,show n+1-(i+1) = n-i by omega]
    unfold den at h ⊢
    refine ⟨by linarith only [h], by linarith only [k], by linarith only [g]⟩

theorem central (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : p ≤ q) (hb : 1/4 ≤ p)
    (hm : m = n+1) :
    |π/(s/(2*p*q))-(m:ℝ)| ≤ 6*√(m:ℝ)+28 := by
  have ht : u m = q := by rw [hm,hc.2.1]
  have he : u m ≤ 4*p := by linarith only [ht,hb,hpq]
  have hz := end_defect hp hq hpq hs hc hm.le (fun _ => by rw [ht]; exact hsmall)
  have hmp : 0 < (m:ℝ) := by rw [hm]; positivity
  have hr := Real.sqrt_pos.mpr hmp
  have g := prefix_error hp hq hpq hs hc hsmall hr he hm.le
  have e : (m:ℝ)*(1/√(m:ℝ))=√(m:ℝ) := by
    rw [← mul_div_assoc,mul_one,div_eq_iff hr.ne',← pow_two,Real.sq_sqrt hmp.le]
  rw [e] at g
  have hw : |π/(s/(2*p*q))-travel u p q s m/(s/(2*p*q))| ≤ 8 := by
    rw [← sub_div,abs_of_nonneg (div_nonneg hz.1 (by positivity)),
        div_le_iff₀ (by positivity : 0 < s/(2*p*q)),
        show 8*(s/(2*p*q))=4*s/(p*q) by ring]
    exact hz.2
  apply le_trans (abs_sub_le _ (travel u p q s m / (s/(2*p*q))) _)
  linarith only [g,hw]

theorem half (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hsmall : p ≤ q) (hw : window n m p) (hm : 0 < m) :
    |π/(s/(2*p*q))-(m:ℝ)| ≤ 6*√(m:ℝ)+36 := by
  rcases hw with ⟨hb,he⟩|⟨k,hl,hu,hb⟩
  · linarith only [central hp hq hpq hs hc hsmall hb he]
  · exact length_error hp hq hpq hs hc hsmall hl hu hb hm

theorem all_bias (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1) (hs : 0 < s)
    (hc : chain n p q s u) (hw : window n m (min p q)) (hm : 0 < m) :
    |π/(s/(2*p*q))-(m:ℝ)| ≤ 6*√(m:ℝ)+36 := by
  rcases le_total p q with h|h
  · rw [min_eq_left h] at hw
    exact half hp hq hpq hs hc h hw hm
  · rw [min_eq_right h] at hw
    rw [show 2*p*q=2*q*p by ring]
    exact half hq hp (by linarith) hs (mirror hc) h hw hm

/-- Quantitative phase approximation for the actual minimax risk. -/
theorem result (hp : 0 < p) (hq : 0 < q) (hpq : p+q=1)
    (hn : 0 < n) (hw : window n m (min p q)) (hm : 0 < m) :
    ∃ t, IsLeast (achievable n p q) t ∧ p*q/2 ≤ t ∧ t < p*q ∧
      |π/(√(p*q-t)/(2*p*q))-(m:ℝ)| ≤ 6*√(m:ℝ)+36 := by
  obtain ⟨t,ht,hl,hu,hc⟩ := exists_exact hp hq hpq hn
  exact ⟨t,ht,hl,hu,all_bias hp hq hpq (Real.sqrt_pos.mpr (sub_pos.mpr hu)) hc hw hm⟩

#print axioms mirror
#print axioms central
#print axioms half
#print axioms all_bias
#print axioms result
end
end Periodic.PhaseMinimax
