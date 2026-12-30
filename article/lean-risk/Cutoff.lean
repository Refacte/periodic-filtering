import Frame
import Certified

namespace Periodic.Cutoff
noncomputable section
open Grid Frame Quartic
set_option maxHeartbeats 1600000

variable {N : ℕ} {p : ℝ → ℝ}

theorem zero_cell (hs : ∀ t, (N:ℝ) ≤ t → p t = 0) {i : ℕ} (hi : N ≤ i)
    (t : ℝ) (ht : 0 ≤ t) : Physical.cells p i t = 0 :=
  hs _ (le_add_of_le_of_nonneg (by exact_mod_cast hi : (N:ℝ) ≤ i) ht)

theorem zero_hat (hs : ∀ t, (N:ℝ) ≤ t → p t = 0) {i : ℕ} (hi : N ≤ i) :
    Physical.L (Physical.cells p i) = 0 ∧ Physical.R (Physical.cells p i) = 0 := by
  unfold Physical.L Physical.R
  constructor <;>
    calc
      _ = ∫ _ : ℝ in (0:ℝ)..1, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        simp only [zero_cell hs hi _ ht.1,mul_zero]
      _ = _ := by simp

theorem zero_primitive {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ t → f t = 0) :
    ∀ t, 0 ≤ t → Physical.primitive f t = 0 := by
  intro t ht
  unfold Physical.primitive
  calc
    _ = ∫ _ : ℝ in (0:ℝ)..t, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro x h
      rw [Set.uIcc_of_le ht] at h
      exact hf x h.1
    _ = _ := by simp

theorem zero_cost (hs : ∀ t, (N:ℝ) ≤ t → p t = 0) {i : ℕ} (hi : N ≤ i) :
    Link.integral p i 0 0 = 0 := by
  have hu := zero_primitive (zero_primitive (zero_cell hs hi))
  unfold Link.integral
  calc
    _ = ∫ _ : ℝ in (0:ℝ)..1, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [Physical.kernel,hu _ ht.1,hu 1 zero_le_one,add_zero,sub_zero,zero_mul,abs_zero]
    _ = _ := by simp

theorem agrees (hp : Continuous p) (hs : ∀ t, (N:ℝ) ≤ t → p t = 0)
    {x : Path} (hx : admits N x) (i : ℕ) :
    Moments.weights (Hat.hat p) x i = tap (Physical.cells p) N x i := by
  rw [← (Link.agreement hp x i).1,Physical.split_tap hx.1,tap]
  have he : Physical.incoming (Physical.cells p) x i =
      if 0 < i then Physical.R (Physical.cells p (i-1)) + x i - x (i-1) else 0 := by
    cases i with
    | zero => simp [Physical.incoming]
    | succ j => simp [Physical.incoming]
  rw [he,add_comm]
  by_cases h : i < N
  · rw [if_pos h]
  · have hi : N ≤ i := le_of_not_gt h
    rw [if_neg h,(zero_hat hs hi).1,hx.2 i hi,hx.2 (i+1) (by omega),add_zero,sub_zero]

/-- The terminal tap is included even though every cell at and after N
has zero cost for the padded trial. -/
theorem equal {N : ℕ} (_hn : 1 ≤ N) {p : ℝ → ℝ} (hp : Continuous p)
    (hs : ∀ t, (N:ℝ) ≤ t → p t = 0) {x : Path} (hx : admits N x) (D : ℝ) :
    Objective.J p x D = Frame.J (Physical.cells p) N D x := by
  unfold Objective.J Frame.J smooth Risk.penalty
  have he : Moments.weights (Hat.hat p) x = tap (Physical.cells p) N x := funext (agrees hp hs hx)
  rw [he]
  congr 1
  · apply tsum_eq_sum
    intro i hi
    have h : N ≤ i := le_of_not_gt (fun hi' => hi (Finset.mem_range.mpr hi'))
    change Link.integral p i _ _ = _
    rw [hx.2 i h,hx.2 (i+1) (by omega),zero_cost hs h]
  · apply congrArg (D * ·)
    apply tsum_eq_sum
    intro i hi
    have h : N+1 ≤ i := le_of_not_gt (fun hi' => hi (Finset.mem_range.mpr hi'))
    have h' : N ≤ i-1 := by omega
    simp [tap,show ¬i < N by omega,show 0 < i by omega,
      (zero_hat hs h').2,hx.2 i (by omega),hx.2 (i-1) h',Risk.loss]

theorem positive {N : ℕ} {p : ℝ → ℝ} (h : ∀ t ∈ Set.Ioo (0:ℝ) N, 0 < p t) :
    ∀ i < N, ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < Physical.cells p i x := by
  intro i hi x hx
  have h1 : (i:ℝ)+1 ≤ N := by exact_mod_cast (show i+1 ≤ N from hi)
  exact h _ ⟨add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hx.1,by linarith [hx.2]⟩

theorem strict {y : ℝ} (hy : y < 1) : 0 < 1 - Taper.cut y := by
  let t := Taper.level y
  have hl : t < 1 := lt_of_le_of_lt (min_le_right _ _) (max_lt zero_lt_one hy)
  have ht : 0 ≤ t := (Taper.level_mem _).1
  have he : 1 - Taper.cut y = (1-t)^4 * (1 + 4*t + 10*t^2 + 20*t^3) := by
    change 1 - Taper.shape t = _
    rw [Taper.septic]
    ring
  rw [he]
  have hh : 0 < 1 - t := sub_pos.mpr hl
  positivity

variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k : ℕ}

theorem recent (ha : ∀ i ∈ s, 0 ≤ a i) (_hl : ∀ i ∈ s, 0 < l i)
    (hn : (∑ i ∈ s, a i/l i) = 1) (hk : 1 ≤ k) :
    Continuous (Hat.recent s a l k) ∧
    (∀ t, ((5*k:ℕ):ℝ) ≤ t → Hat.recent s a l k t = 0) ∧
    (∀ t ∈ Set.Ioo (0:ℝ) ((5*k:ℕ):ℝ), 0 < Hat.recent s a l k t) := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨Hat.recent_cont _ _ _ _,?_,?_⟩
  · intro t ht
    push_cast at ht
    have e : 1 ≤ (t-4*k)/k := by rw [le_div_iff₀ h];linarith
    rw [Hat.recent,Taper.after e,sub_self,zero_mul]
  · intro t ht
    have h' := ht.2
    push_cast at h'
    have e : (t-4*k)/k < 1 := by rw [div_lt_iff₀ h];linarith
    obtain ⟨i,hi,hi'⟩ := Certified.nontrivial_bank ha hn
    exact mul_pos (strict e) (Finset.sum_pos'
      (fun j hj => mul_nonneg (ha j hj) (Real.exp_nonneg _))
      ⟨i,hi,mul_pos hi' (Real.exp_pos _)⟩)

theorem transfer {N : ℕ} (hn : 1 ≤ N) {p : ℝ → ℝ} (hp : Continuous p)
    (hs : ∀ t, (N:ℝ) ≤ t → p t = 0) {x : Path} (hx : admits N x) {D : ℝ}
    (hm : ∀ y, admits N y → Frame.J (Physical.cells p) N D x ≤ Frame.J (Physical.cells p) N D y) :
    Objective.optimum p (admits N) D = Frame.J (Physical.cells p) N D x := by
  unfold Objective.optimum
  apply IsLeast.csInf_eq
  refine ⟨⟨x,hx,equal hn hp hs hx D⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rw [equal hn hp hs hy D]
  exact hm y hy

#print axioms zero_cell
#print axioms zero_hat
#print axioms zero_primitive
#print axioms zero_cost
#print axioms agrees
#print axioms equal
#print axioms positive
#print axioms strict
#print axioms recent
#print axioms transfer
end
end Periodic.Cutoff
