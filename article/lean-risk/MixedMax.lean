import MixedRule
import ShiftLimit
namespace Periodic.MixedMax
noncomputable section
open Horizon Grid Model Anchor Set MeasureTheory Filter Mixed
open scoped Topology
set_option maxHeartbeats 1600000
variable {p f g : ℝ → ℝ} {A V : ℝ} {S : Set ℕ}

theorem pos (hp : Normal p) : 0 < mean p := by
  refine (positive hp).lt_of_ne (fun e => ?_)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] (fun t => t*p t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (mem_Ioi.mp ht).le (hp.pos _ ht).le
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn (Anchor.integrable hp).1).mp e.symm
  have he : p =ᵐ[volume.restrict (Ioi (0:ℝ))] (fun _ => (0:ℝ)) := by
    filter_upwards [hz,ae_restrict_mem measurableSet_Ioi] with t h ht
    exact (mul_eq_zero.mp (show t*p t = 0 from h)).resolve_left (mem_Ioi.mp ht).ne'
  have hc := integral_congr_ae he
  rw [hp.one,integral_zero] at hc
  norm_num at hc

theorem bounds (hp : Normal p) :
    ∃ B, ∀ f, feasible S A f → -1 ≤ target p f →
      |f 0| ≤ B ∧ |deriv f 0| ≤ B := by
  obtain ⟨k,hk⟩ := exists_nat_gt (mean p + 1)
  have hm := pos hp
  let m := |moment p|
  let b := 1+(k:ℝ)^2+m+(1+m)/mean p
  have hn : 0 ≤ m := abs_nonneg _
  have h' : 0 ≤ b := by unfold b; positivity
  have hm' : moment p ≤ m := le_abs_self _
  refine ⟨b+1+m+b*mean p,?_⟩
  intro f hf ht
  have hu := ht.trans (major hp hf.1 hf.2.1)
  have h0 : f 0 ≤ 0 := by simpa using hf.2.2.1 0
  have hd : |deriv f 0| ≤ b := by
    rw [abs_le]
    unfold b
    constructor
    · have hb : -(deriv f 0) ≤ (1+m)/mean p :=
        (le_div_iff₀ hm).mpr (by linarith)
      linarith [sq_nonneg (k:ℝ)]
    · have hb : 0 ≤ (1+m)/mean p := by positivity
      rcases le_total 0 (deriv f 0) with h|h
      · have hc := (abs_le.mp (remainder hf.1 hf.2.1 (Nat.cast_nonneg k))).1
        linarith [hf.2.2.1 k,mul_le_mul_of_nonneg_left hk.le h]
      · linarith [sq_nonneg (k:ℝ)]
  have hq := mul_le_mul_of_nonneg_right (abs_le.mp hd).2 hm.le
  have hv := mul_nonneg h' hm.le
  exact ⟨by rw [abs_of_nonpos h0]; linarith,by linarith⟩
variable {B : ℝ} {u : ℕ → ℝ → ℝ}

theorem integrals (hp : Anchor.Normal p)
    (hd : ∀ n, Differentiable ℝ (u n))
    (hl : ∀ n, LipschitzWith 1 (deriv (u n)))
    (hb : ∀ n, |u n 0| ≤ B ∧ |deriv (u n) 0| ≤ B)
    (ht : ∀ t, Tendsto (fun n => u n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => target p (u n)) atTop (𝓝 (target p f)) := by
  let g := fun n : ℕ => fun t : ℝ => u n t * p t
  have hi : IntegrableOn (fun t => (2*B+1)*((1+t^2)*p t)) (Ioi (0:ℝ)) := by
    have z := (hp.toDensity.finite.add (Anchor.integrable hp).2).const_mul (2*B+1)
    simpa only [add_mul,one_mul,Pi.add_def] using z
  have meas : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioi 0)) :=
    fun n => ((hd n).continuous.mul hp.cont).aestronglyMeasurable
  have hg : ∀ n, ∀ᵐ x ∂volume.restrict (Ioi 0), ‖g n x‖ ≤ (2*B+1)*((1+x^2)*p x) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have a := hp.pos x hx
    have b : 0 ≤ B := (abs_nonneg _).trans (hb n).1
    · unfold g
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos a,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ a.le
      exact (Growth.polynomial (hd n) (hl n) (mem_Ioi.mp hx).le).trans
        (mul_le_mul_of_nonneg_right (by linarith [(hb n).1,(hb n).2]) (by positivity))
  have hw : ∀ᵐ x ∂volume.restrict (Ioi 0), Tendsto (fun n => g n x) atTop (𝓝 (f x*p x)) :=
    Eventually.of_forall fun x => (ht x).mul_const _
  exact tendsto_integral_of_dominated_convergence _ meas hi hg hw

#print axioms pos
#print axioms bounds
#print axioms integrals
end
end Periodic.MixedMax
