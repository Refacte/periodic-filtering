import RowLens
import RowWave
namespace Periodic.RowImage
open Set MeasureTheory RowWave RowLens
noncomputable section
set_option maxHeartbeats 2500000
variable {x y l r : ℝ} {f : ℝ → ℝ}

theorem into (h : good f) : pair (first f) (right f) := by
  obtain ⟨k,p,q⟩ := negative h
  have t := square k
  rw [p,q] at t
  have z := square h
  have a : 0 ≤ first f+1/2 := by
    rw [decompose h]
    linarith only [t,sq_nonneg (total f+1)]
  have b : first f+1/2 ≤ 1 := by
    rw [decompose h]
    linarith only [z,sq_nonneg (-total f+1)]
  refine ⟨a,b,?_,?_,?_,?_⟩
  · linarith only [z,sq_nonneg (total f+1)]
  · linarith only [t,sq_nonneg (-total f+1)]
  · rw [decompose h]
    linarith only [t]
  rw [decompose h]
  linarith only [z]

def strip (l r t : ℝ) := 1+wave l t-wave r t

theorem expose (a : 0 ≤ l) (b : l ≤ r) (c : r ≤ 1) :
    good (strip l r) ∧ total (strip l r) = 1-2*(r-l) ∧
      right (strip l r) = 1/2-(r^2-l^2) := by
  obtain ⟨p,u,v⟩ := wave_moments a (b.trans c)
  obtain ⟨q,s,w⟩ := wave_moments (a.trans b) c
  have e : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
  have i : IntervalIntegrable (fun t : ℝ => t) volume 0 1 :=
    continuous_id'.intervalIntegrable _ _
  have changef : (fun t => t*strip l r t) =
      (fun t => t+t*wave l t-t*wave r t) := by
    ext t
    unfold strip
    ring
  refine ⟨⟨?_,(e.add p.2.1).sub q.2.1,?_⟩,?_,?_⟩
  · intro t _
    unfold strip wave
    split <;> split <;> norm_num
    linarith
  · rw [changef]
    exact (i.add p.2.2).sub q.2.2
  · unfold total strip
    rw [intervalIntegral.integral_sub (e.add p.2.1) q.2.1,
      intervalIntegral.integral_add e p.2.1,intervalIntegral.integral_const,smul_eq_mul]
    unfold total at u s
    linarith only [u,s]
  unfold right
  rw [changef,intervalIntegral.integral_sub (i.add p.2.2) q.2.2,
    intervalIntegral.integral_add i p.2.2,integral_id]
  unfold right at v w
  linarith only [v,w]

theorem image : pair x y ↔ ∃ f, good f ∧ first f = x ∧ right f = y := by
  constructor
  · intro h
    obtain ⟨l,r,a,b,c,u,v⟩ := MomentLens.realize h
    obtain ⟨p,m,n⟩ := expose a b c
    refine ⟨strip l r,p,?_,by linarith only [v,n]⟩
    rw [decompose p]
    linarith only [u,m,n]
  rintro ⟨f,k,rfl,rfl⟩
  exact into k

#print axioms into
#print axioms expose
#print axioms image
end
end Periodic.RowImage
