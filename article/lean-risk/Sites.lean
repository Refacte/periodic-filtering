import Control
import Reserve
import PolyWindow
import Bulk

namespace Periodic.Concrete
noncomputable section
open Setup Grid Theory Control Regularity Edges
set_option maxHeartbeats 1800000
variable {ι : Type*} {s : Finset ι} {a l : ι → ℝ} {k j : ℕ} {b : Bool}

theorem actual (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (hk : m ≤ k) (b : Bool) : jets s a l b k := by
  intro j h hp
  obtain ⟨w⟩ := PolyWindow.jet hk h
  exact Bulk.regular (fun i hi => ha i (slow_le _ _ hi))
    (fun i hi => hl i (slow_le _ _ hi))
    (fun _ hi => (Finset.mem_filter.mp hi).2) w hp

theorem hat_upper {f : ℝ → ℝ} (hc : Continuous f) (hm : Antitone f) (j : ℕ) :
    Hat.hat f (j+1) ≤ f j := by
  rw [Hat.hat,if_neg (Nat.succ_ne_zero j)]
  have h : Continuous (fun t : ℝ => t*f (↑(j+1:ℕ)-1+t)+(1-t)*f (↑(j+1:ℕ)+t)) := by
    fun_prop
  calc
    _ ≤ ∫ _ : ℝ in (0:ℝ)..1, f j := by
      apply intervalIntegral.integral_mono_on zero_le_one (h.intervalIntegrable _ _)
        intervalIntegrable_const
      intro t ht
      simp only [Nat.cast_add,Nat.cast_one]
      have u := mul_le_mul_of_nonneg_left
        (hm (show (j:ℝ) ≤ j+1-1+t by linarith [ht.1])) ht.1
      have v := mul_le_mul_of_nonneg_left
        (hm (show (j:ℝ) ≤ j+1+t by linarith [ht.1])) (sub_nonneg.mpr ht.2)
      linarith
    _ = f j := by simp

theorem lower (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (b : Bool) (k j : ℕ) :
    A (slow s l) a l b k (j+2) ≤ Hat.hat (prof s a l b k) (j+1) := by
  rw [Hat.hat,if_neg (Nat.succ_ne_zero j)]
  apply Taper.mass_floor (cont _ _ _ _ _)
  intro x h u
  simp only [Nat.cast_add,Nat.cast_one] at h u
  apply le_trans _ (between ha hl b k j (show (j:ℝ) ≤ x by linarith)).1
  apply mono (s:=slow s l) (fun i hi => ha i (slow_le _ _ hi))
    (fun i hi => hl i (slow_le _ _ hi)) b k
  push_cast
  linarith

theorem step (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i) (b : Bool)
    (k j : ℕ) : A (slow s l) a l b k (j+1) ≤ A (slow s l) a l b k j :=
  mono (s:=slow s l) (fun i hi => ha i (slow_le _ _ hi))
    (fun i hi => hl i (slow_le _ _ hi)) b k (by exact_mod_cast Nat.le_succ j : (j:ℝ) ≤ ↑(j+1:ℕ))

theorem ann (ha : ∀ i ∈ s, 0 ≤ a i) (l : ι → ℝ) (b : Bool) (k j : ℕ) :
    0 ≤ A (slow s l) a l b k j :=
  nn (s:=slow s l) (fun i hi => ha i (slow_le _ _ hi)) l b k j

theorem earlier (hr : reg b k (j+1)) : reg b k j :=
  hr.imp_right fun e => by omega

theorem tap (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (h : m ≤ k) (hk : 1 ≤ k) (b : Bool) (D : ℝ) (j : ℕ) :
    margin (book ha hl b hk D) j (r s a l b k j + r s a l b k (j+1)) := by
  let X := A (slow s l) a l b k
  let y := Hat.hat (prof s a l b k) (j+1)
  have hy : X (j+2) ≤ y := lower ha hl b k j
  have h₀ : 0 ≤ X j := ann ha l b k j
  have h₁ : 0 ≤ X (j+1) := ann ha l b k _
  have h₂ : 0 ≤ X (j+2) := ann ha l b k _
  have e : X (j+1) ≤ X j := step ha hl b k j
  have f : X (j+2) ≤ X (j+1) := step ha hl b k (j+1)
  let t := y + 2 * (3/32 * X (j+1)) - 3/32 * X j - 3/32 * X (j+2)
  have ht : Moments.weights (book ha hl b hk D).hats (ideal (book ha hl b hk D)) (j+1) = t := by
    rw [Moments.weights,Nat.add_sub_cancel]
    rfl
  unfold margin
  rw [ht]
  by_cases hw : reg b k (j+1)
  · have hu : reg b k j := earlier hw
    have p : 4*X j ≤ 5*X (j+1) := ratio (actual ha hl h b) hu h₁
    have q' : 4*X (j+1) ≤ 5*X (j+2) := ratio (actual ha hl h b) hw h₂
    left
    change X j ≤ 2*X (j+1) ∧ X (j+2) ≤ 2*X (j+1) ∧ X (j+1)/2 ≤ t
    unfold t
    exact ⟨by linarith,by linarith,by linarith⟩
  · right
    change (|t| + X j + 2*X (j+1) + X (j+2))/8 ≤ _
    have htop : y ≤ X j + G s a l j :=
      (hat_upper (cont s a l b k) (mono ha hl b k) j).trans (between ha hl b k j le_rfl).2
    have hg := Reserve.gpos ha l j
    have hu : |t| ≤ 2*X j + G s a l j := by
      unfold t
      rw [abs_le]
      constructor <;> linarith
    have hedge : X j ≤ terminal s a l b k j := Reserve.edge ha hl h hw
    linarith only [hu,e,f,hg,hedge,h₀,Reserve.paid ha hl b k j,Reserve.positive ha hl b k (j+1)]

theorem flat (h : ¬reg b k j ∨ A (slow s l) a l b k j = 0) :
    q s a l b k j = 0 := by
  rcases h with h|h
  · simp [q,h]
  · simp [q,v,h]

theorem outer (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (h : m ≤ k) (hk : 1 ≤ k) (D : ℝ)
    (ho : ¬reg b k j ∨ A (slow s l) a l b k j = 0) :
    Nonempty (Outside (book ha hl b hk D) j (r s a l b k j)) := by
  have e := step ha hl b k j
  have h₀ := ann ha l b k j
  have h₁ := ann ha l b k (j+1)
  have ho' : ¬reg b k (j+1) ∨ A (slow s l) a l b k (j+1) = 0 := by
    rcases ho with h|h
    · exact Or.inl (mt earlier h)
    · right; linarith
  let f := prof s a l b k
  refine ⟨⟨K f j 0 0,(kernel (cont s a l b k) j 0 0).cont,flat ho,flat ho',?_,?_,?_⟩⟩
  · intro u v
    simpa only [sub_zero] using represent f j 0 0 u v
  · exact intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  · have ub : A s a l b k j ≤ A (slow s l) a l b k j + G s a l j :=
      (between ha hl b k j le_rfl).2
    have hh : A (slow s l) a l b k j ≤ terminal s a l b k j := by
      rcases ho with hm|hz
      · apply Reserve.edge ha hl h
        exact mt earlier hm
      · rw [hz]; exact Reserve.tpos ha hl b k j
    change 4*(Local.normCell (K (prof s a l b k) j 0 0) 0 0 +
      A (slow s l) a l b k j + A (slow s l) a l b k (j+1)) ≤ _
    linarith only [Reserve.paid ha hl b k j,Reserve.gpos ha l j,hh,e,h₀,ub,sag ha hl b k j]

/-- Both physical records. Only the signs of the coefficients and
rates, the actual width and the integer budget enter the hypotheses. -/
def sites (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (h : m ≤ k) (hk : 1 ≤ k) (b : Bool) {D : ℝ} (hD : 0 ≤ D) :
    Sites s a l (book ha hl b hk D) k L M where
  errors := Reserve.major ha hl h b
  width := le_min hD (by norm_num)
  clip := min_le_right _ _
  sums := sums ha hl b hk D
  site := by
    intro j hj
    by_cases hpos : reg b k j ∧ 0 < A (slow s l) a l b k j
    · left
      exact Control.compare ha hl (actual ha hl h b) (fun _ h' => Reserve.edge ha hl h h')
        hpos.1 hpos.2 hj hk D
    · right
      exact outer ha hl h hk D (or_iff_not_imp_left.mpr fun g =>
        le_antisymm (le_of_not_gt (fun v => hpos ⟨not_not.mp g,v⟩)) (ann ha l b k j))
  tap j _ := tap ha hl h hk b D j

theorem both (ha : ∀ i ∈ s, 0 ≤ a i) (hl : ∀ i ∈ s, 0 < l i)
    (h : m ≤ k) (hk : 1 ≤ k) {D : ℝ} (hD : 0 ≤ D) :
    Nonempty (Sites s a l (book ha hl false hk D) k L M) ∧
    Nonempty (Sites s a l (book ha hl true hk D) k L M) :=
  ⟨⟨sites ha hl h hk false hD⟩,⟨sites ha hl h hk true hD⟩⟩

#print axioms actual
#print axioms hat_upper
#print axioms lower
#print axioms step
#print axioms ann
#print axioms earlier
#print axioms tap
#print axioms flat
#print axioms outer
#print axioms both
end
end Periodic.Concrete
