import Theory
namespace Periodic.Scale
noncomputable section
open Grid Theory Bank Setup
set_option maxHeartbeats 1500000

/-- Mixed forward difference with steps 1/4 and 1/2. Each of
the four translated intervals contributes once to the norm. -/
theorem mixed {f p q : ℝ → ℝ} (g : Local.Cell f p q) {c : ℝ}
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, c ≤ q t) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/4)) :
    c/8 ≤ |f x| + |f (1/4+x)| + |f (1/2+x)| + |f (3/4+x)| := by
  let u (z : ℝ) := f (1/2+z) - f z
  let v (z : ℝ) := p (1/2+z) - p z
  have d : ∀ z ∈ Set.Ioo x (1/4+x), HasDerivAt u (v z) z := by
    intro z hz
    have m := g.first (1/2+z) ⟨by linarith [hx.1,hz.1], by linarith [hx.2,hz.2]⟩
    have n := g.first z ⟨by linarith [hx.1,hz.1], by linarith [hx.2,hz.2]⟩
    simpa only [mul_one] using (m.comp z ((hasDerivAt_id' z).const_add (1/2:ℝ))).sub n
  have cont : Continuous u :=
    (g.cont.comp (continuous_const.add continuous_id')).sub g.cont
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope u v (by linarith : x < 1/4+x) cont.continuousOn d
  have hd (y : ℝ) (hy : y ∈ Set.Ioo z (1/2+z)) : y ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨by linarith [hx.1,hz.1,hy.1],by linarith [hx.2,hz.2,hy.2]⟩
  obtain ⟨y,hy,hp⟩ := exists_hasDerivAt_eq_slope p q (by linarith : z < 1/2+z)
    g.slope.continuousOn (fun y h => g.second y (hd y h))
  unfold u v at he
  rw [show 1/2+(1/4+x) = (3:ℝ)/4+x by ring, add_sub_cancel_right] at he
  rw [add_sub_cancel_right] at hp
  linarith only [he,hp,h y (hd y hy),le_abs_self (f (3/4+x)),le_abs_self (f x),
    neg_le_abs (f (1/4+x)),neg_le_abs (f (1/2+x))]

theorem local_bound {f p q : ℝ → ℝ} (g : Local.Cell f p q) {c : ℝ}
    (h : ∀ t ∈ Set.Ioo (0:ℝ) 1, c ≤ q t) :
    c/32 ≤ ∫ x in (0:ℝ)..1, |f x| := by
  let F := fun x => |f x|
  have hf : Continuous F := g.cont.abs
  let U (a : ℝ) := fun x => F (a+x)
  have hu (a : ℝ) : Continuous (U a) := hf.comp (continuous_const.add continuous_id')
  have L : c/32 ≤ ∫ x in (0:ℝ)..1/4, F x + U (1/4) x + U (1/2) x + U (3/4) x := by
    have H : (∫ _ : ℝ in (0:ℝ)..1/4, c/8) ≤ ∫ x in (0:ℝ)..1/4, F x + U (1/4) x + U (1/2) x + U (3/4) x := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1/4)
      ((continuous_const (y:=c/8) : Continuous (fun _ : ℝ => c/8)).intervalIntegrable _ _)
      ((((hf.add (hu (1/4))).add (hu (1/2))).add (hu (3/4))).intervalIntegrable _ _)
      (fun t ht => mixed g h ht)
    rw [intervalIntegral.integral_const,smul_eq_mul] at H
    exact le_trans (le_of_eq (by ring)) H
  have h₂ : Continuous (fun x => F x + U (1/4) x) := hf.add (hu _)
  have h₃ : Continuous (fun x => F x + U (1/4) x + U (1/2) x) := h₂.add (hu _)
  rw [intervalIntegral.integral_add (h₃.intervalIntegrable _ _) ((hu (3/4)).intervalIntegrable _ _),
    intervalIntegral.integral_add (h₂.intervalIntegrable _ _) ((hu (1/2)).intervalIntegrable _ _),
    intervalIntegral.integral_add (hf.intervalIntegrable _ _) ((hu (1/4)).intervalIntegrable _ _)] at L
  have he (a : ℝ) : (∫ x in (0:ℝ)..1/4, U a x) = ∫ x in a..(a+1/4), F x := by
    simpa only [add_zero] using (intervalIntegral.integral_comp_add_left (a:=0) (b:=1/4) F a)
  rw [he,he,he,show (1:ℝ)/4+1/4=1/2 by norm_num,show (1:ℝ)/2+1/4=3/4 by norm_num,
    show (3:ℝ)/4+1/4=1 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)] at L
  exact L

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k j : ℕ} {b : Bool} {D : ℝ}

theorem row_nonneg (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (b : Bool) (hk : 1 ≤ k) (hw : 0 ≤ D) (x : Path) (j : ℕ) :
    0 ≤ row (book ha hl b hk D) x j :=
  add_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _))
    (mul_nonneg (le_min hw (by norm_num)) (Risk.loss_bounds _).1)

theorem samples (s : Finset ι) (a l : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i) :
    HasSum (fun j : ℕ => Hat.profile s a l ↑(j+1:ℕ)) (total s a l) := by
  simpa only [Nat.cast_add,Nat.cast_one,sub_self,mul_zero,neg_zero,Real.exp_zero,one_mul,total]
    using (Area.exact_bank s a l hl 1).2.2

theorem scale (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hk : 1 ≤ k) (hw : 0 ≤ D) {x : Path} (hx : Summable x) :
    total s a l ≤ 32 * cost (book ha hl false hk D) x := by
  have h := samples s a l hl
  have e := (sums ha hl false hk D x hx).mul_left (32:ℝ)
  rw [← h.tsum_eq,cost,← tsum_mul_left]
  apply h.summable.tsum_le_tsum _ e
  intro j
  let d := book ha hl false hk D
  have g : Hat.profile s a l ↑(j+1:ℕ) / 32 ≤ d.cell j (x j) (x (j+1)) := by
    apply local_bound (kernel (cont s a l false k) j (x j) (x (j+1)))
    intro t ht
    simp only [Physical.cells,prof,w,Bool.false_eq_true,if_false,one_mul]
    apply falling ha hl
    push_cast
    linarith [ht.2]
  have hp : 0 ≤ penalty d x j :=
    mul_nonneg (le_min hw (by norm_num)) (Risk.loss_bounds _).1
  change Hat.profile s a l ↑(j+1:ℕ) ≤ 32 * (d.cell j (x j) (x (j+1)) + penalty d x j)
  linarith

#print axioms mixed
#print axioms local_bound
#print axioms row_nonneg
#print axioms samples
#print axioms scale
end
end Periodic.Scale
