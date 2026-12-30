import GridSchedule
namespace Periodic.GridWidth
noncomputable section
open InverseIteration
set_option maxHeartbeats 1200000
variable {u δ w d l r y R W : ℝ}

theorem cut (h : |y-d| ≤ u/16+w^2/128) (h₁ : 0 ≤ d) (h₂ : d ≤ w)
    (hl : u/16+w^2/128 ≤ R) (hr : R ≤ u/16+w^2/128+δ) (hg : δ ≤ u/512) :
    max 0 (y-R) ≤ d ∧ d ≤ min w (y+R) ∧
    min w (y+R)-max 0 (y-R) ≤ u/4+w^2/64 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  have g : 0 ≤ δ := by linarith only [hl,hr]
  exact ⟨max_le h₁ (by linarith),le_min h₂ (by linarith),by
    linarith only [min_le_right w (y+R),le_max_right (0:ℝ) (y-R),hr,hg,g]⟩

theorem shrinking (hw : 2*u < w) (h0 : 0 ≤ w) (h3 : w ≤ 3)
    (h : W ≤ u/4+w^2/64) : W < w := by
  nlinarith

theorem active (h₂ : 2*u < W) (h : W ≤ u/4+w^2/64) : W ≤ w^2/8 := by
  linarith only [h,h₂,sq_nonneg w]

theorem decay {w : ℕ → ℝ} {k : ℕ} (hi : w 0 ≤ 3)
    (hw : ∀ i < k, 0 ≤ w i) (hs : ∀ i < k, w (i+1) ≤ u/4+w i^2/64)
    (ha : ∀ i < k, 2*u < w (i+1)) :
    w k ≤ 8 * unit (2^k) := by
  induction k with
  | zero => norm_num [unit]; linarith
  | succ k ih =>
    have h := ih (fun i h => hw i (by omega)) (fun i h => hs i (by omega))
      (fun i h => ha i (by omega))
    have g := active (ha k (by omega)) (hs k (by omega))
    have q := pow_le_pow_left₀ (hw k (by omega)) h 2
    rw [unit,pow_succ,pow_mul]
    unfold unit at q
    apply g.trans
    refine (div_le_div_of_nonneg_right q (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    field_simp
    norm_num

theorem stop {w : ℕ → ℝ} {p k : ℕ} (hn : k = 2+(p+1).size) (hi : w 0 ≤ 3)
    (hw : ∀ i < k, 0 ≤ w i) (hs : ∀ i < k, w (i+1) ≤ unit p/4+w i^2/64) :
    ∃ i < k, w (i+1) ≤ 2*unit p := by
  by_contra! h
  have hb := decay hi hw hs h
  have hg : p+2 ≤ 2^k := by
    rw [hn,pow_add]
    have := Nat.lt_size_self (p+1)
    omega
  have he : 8 * unit (2^k) ≤ 2 * unit p := by
    unfold unit
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hg
    rw [pow_add] at hu
    field_simp
    linarith only [hu]
  have t := h (k-1) (by omega)
  rw [show k-1+1=k by omega] at t
  exact (not_lt_of_ge (hb.trans he)) t

#print axioms cut
#print axioms shrinking
#print axioms active
#print axioms decay
#print axioms stop
end
end Periodic.GridWidth
