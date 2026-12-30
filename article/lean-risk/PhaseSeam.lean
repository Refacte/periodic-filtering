import PhaseProfile
namespace Periodic.PhaseSeam
noncomputable section
open Real Filter Periodic.CriticalChains Periodic.CriticalLog Periodic.CriticalRate
open Periodic.CriticalRoot Periodic.PhaseProfile
open scoped Topology
set_option maxHeartbeats 1200000
variable {x : ℝ}

theorem identity (hx : 0 < x) (n : ℕ) : b (F x) (n+1) = b x n := by
  induction n with
  | zero =>
    rw [b,b,b,F,show 1+2*(x+x^2/2)=(1+x)^2 by ring,sqrt_sq (by positivity)]
    ring
  | succ n ih => rw [b,ih,b]

theorem abel (hx : 0 < x) : phase (F x) = phase x - 1 := by
  have hf : 0 < F x := by unfold F; positivity
  have h := (right_sum hf).tsum_eq_zero_add
  have hu : (fun i : ℕ => E (b (F x) (i+1+1))) = (fun i : ℕ => E (b x (i+1))) := by
    funext i
    rw [identity hx]
  change (∑' i, E (b (F x) (i+1))) =
    E (b (F x) (0+1)) + ∑' i, E (b (F x) (i+1+1)) at h
  rw [hu,identity hx] at h
  change _ = E x + _ at h
  unfold phase
  rw [h]
  linarith only [increment (by linarith : -1 ≤ x) hx.ne']

theorem rate (hx : 4/5 ≤ x) : g 0 (F x) = 2*g 0 x := by
  have hf : 4/5 ≤ F x := by unfold F; nlinarith
  have h := (limit (v := 0) le_rfl (by norm_num) hx).comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique (limit (v := 0) le_rfl (by norm_num) hf)
  apply (h.const_mul (2:ℝ)).congr'
  filter_upwards with n
  change 2 * scaled 0 x (n+1) = scaled 0 (F x) n
  have he : y 0 x (n+1) = y 0 (F x) n := by
    unfold y
    rw [Function.iterate_succ_apply,show f 0 (1+x) = 1+F x by unfold f F; ring]
  rw [scaled,scaled,he,pow_succ]
  field_simp

theorem shift : r 2 = F (r 1) := by
  obtain ⟨a,_,b⟩ := spec (t := 1) le_rfl (by norm_num)
  obtain ⟨c,_,d⟩ := spec (t := 2) (by norm_num) le_rfl
  apply (CriticalStrict.strict (v := 0) le_rfl (by norm_num)).injOn c.le
    (show 4/5 ≤ F (r 1) by unfold F; nlinarith)
  rw [d,rate a.le,b]
  norm_num

theorem seam : Φ 2 = Φ 1 - 1 := by
  unfold Φ
  rw [shift,abel (PhaseArgument.range (show (1:ℝ) ∈ Set.Icc 1 2 by norm_num)).1]

#print axioms identity
#print axioms abel
#print axioms rate
#print axioms shift
#print axioms seam
end
end Periodic.PhaseSeam
