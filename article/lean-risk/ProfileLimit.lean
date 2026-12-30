import ProfileLaw
namespace Periodic.ProfileLimit
noncomputable section
open Set ProfileCell ProfileUnique
set_option maxHeartbeats 2000000

variable {d u v r : ℝ} {x y : ℕ → ℝ}

/-- Reduction after passing to a bounded limiting tail. The positive
lengths in the joined quadratic are u and v. -/
theorem identify (hd : d ∈ Ioc (0:ℝ) 0.0017)
    (hu : u < 1) (hv : 0 ≤ v) (h1 : (1-u)^2=d) (h2 : u^2+v^2=1+2*d)
    (first : x 0=(2-u)*v) (initial : a (x 0) (x 1)+2*v-v^2-1/2+d=0)
    (tail : ProfileFlux.balances x) (hb : ∃ M : ℝ, ∀ n, |x n| ≤ M) :
    Solution (Real.sqrt d) x := by
  have hu' : Real.sqrt d = 1-u := by rw [← h1,Real.sqrt_sq (sub_nonneg.mpr hu.le)]
  have h : root (Real.sqrt d) = v := by
    unfold root
    rw [hu',show 2*(1-u)+(1-u)^2=v^2 by linarith only [h1,h2],Real.sqrt_sq hv]
  refine ⟨⟨Real.sqrt_pos.mpr hd.1,?_⟩,?_,?_,tail,hb⟩
  · exact (Real.sqrt_lt_sqrt hd.1.le (show d < (0.05:ℝ)^2 by linarith only [hd.2])).trans_eq
      (Real.sqrt_sq (by norm_num))
  · unfold start
    rw [h,hu',first]
    ring
  · unfold boundary
    rw [h,Real.sq_sqrt hd.1.le]
    linarith only [initial]

theorem depth (h : Solution r y) (hd : d ∈ Ioc (0:ℝ) 0.0017)
    (hu : u < 1) (hv : 0 ≤ v) (h1 : (1-u)^2=d) (h2 : u^2+v^2=1+2*d)
    (first : x 0=(2-u)*v) (initial : a (x 0) (x 1)+2*v-v^2-1/2+d=0)
    (tail : ProfileFlux.balances x) (hb : ∃ M : ℝ, ∀ n, |x n| ≤ M) :
    d = r^2 ∧ x = y := by
  have a := identify hd hu hv h1 h2 first initial tail hb
  obtain ⟨p,e⟩ := ProfileUnique.unique h a
    (fun n => (ProfileLaw.ordinates h n).1)
  exact ⟨by rw [p,Real.sq_sqrt hd.1.le],e.symm⟩

#print axioms identify
#print axioms depth
end
end Periodic.ProfileLimit
