import PoleBands
namespace Periodic.EvenBound
noncomputable section
set_option maxHeartbeats 2200000

/-- The alternative on the right is the normalized height sandwich. -/
theorem shorten {a b s t : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (g : a^2 ≤ b^2 + s^2) (ht : t ≤ a-b)
    (small : b < 0.51*s → ∃ x : ℝ, 5*t ≤ x ∧ x < 3*s) :
    t ≤ 0.625*s := by
  by_cases h : b < 0.51*s
  · obtain ⟨_,h₁,h₂⟩ := small h
    linarith
  by_contra! q
  have w : b+0.625*s < a := by linarith
  have r := mul_self_lt_mul_self (show 0 ≤ b + 0.625*s by positivity) w
  nlinarith only [r,g,mul_le_mul_of_nonneg_right (not_lt.mp h) hs.le, sq_nonneg s]

theorem enter {q e : ℝ} (hq : 0 < q) (hu : q ≤ 1/2400) (he : 0 ≤ e)
    (h : e ≤ 0.312) (hr : e*((1-e)^2-0.37) ≤ 2*q) :
    e < 4*q := by
  have step (k : ℝ) (a : e ≤ k) (b : k ≤ 1) : e*((1-k)^2-0.37) ≤ 2*q := by
    apply le_trans _ hr
    apply mul_le_mul_of_nonneg_left _ he
    apply sub_le_sub _ (le_refl _)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have h₁ := step 0.312 h (by norm_num)
  have h₂ := step 0.009 (by linarith) (by norm_num)
  linarith

theorem localBound {s u q t e d : ℝ} (hs : s^2=16*u) (h : u ≤ q) (hq : 0 < q)
    (hu : q ≤ 1/2400) (ht : 0 ≤ t) (hw : t ≤ 0.625*s)
    (he : 0 ≤ e) (hb : e ≤ 0.312) (hr : e*((1-e)^2-0.37) ≤ 2*q)
    (hd : d ≤ (6*q)^4) : t^2+2*e-e^2+d ≤ 16*q := by
  have h₁ := enter hq hu he hb hr
  have hh : q^3 ≤ (1/2400:ℝ)^3 := by gcongr
  have h₂ := mul_le_mul_of_nonneg_right hh hq.le
  have h₃ : t^2 ≤ (0.625*s)^2 := by gcongr
  nlinarith only [h₁,h₂,h₃,hs,h,hd,hq,sq_nonneg e]

structure Data (q X : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < q j
  mono : Monotone q
  base : X 0 ≤ 10*q 0
  pair : ∀ j, q (j+2) ≤ 1/2400 → X j ≤ 16*q j →
    ∃ s a b t e d : ℝ, 0 < s ∧ s^2=16*q j ∧ 0 ≤ b ∧ a^2 ≤ b^2+s^2 ∧
    0 ≤ t ∧ t ≤ a-b ∧ (b < 0.51*s → ∃ x : ℝ, 5*t ≤ x ∧ x < 3*s) ∧
    0 ≤ e ∧ e ≤ 0.312 ∧ e*((1-e)^2-0.37) ≤ 2*q (j+2) ∧
    d ≤ (6*q (j+2))^4 ∧ X (j+2)=t^2+2*e-e^2+d

variable {q X : ℕ → ℝ} (h : Data q X)
include h

theorem front (n : ℕ) (h₁ : q (2*n) ≤ 1/2400) : X (2*n) ≤ 16*q (2*n) := by
  induction n with
  | zero => simp only [mul_zero]; linarith [h.base,h.pos 0]
  | succ n ih =>
    rw [Nat.mul_succ] at h₁ ⊢
    have v := h.mono (show 2*n ≤ 2*n+2 by omega)
    obtain ⟨s,a,b,t,e,d,hs,hu,hb,hg,ht,hw,hb',he,hr,hr',hd,hx⟩ :=
      h.pair _ h₁ (ih (v.trans h₁))
    rw [hx]
    exact localBound hu v (h.pos _) h₁ ht (shorten hs hb hg hw hb') he hr hr' hd

theorem parity (k : ℕ) 
    (barrier : ¬ Even k → q (k-3) ≤ 1/2400 ∧ 0.946 < X (k-3)) : Even k := by
  by_contra hne
  specialize barrier hne
  rw [Nat.even_iff] at hne
  let n := (k-3)/2
  have eq : k-3=2*n := by unfold n; omega
  rw [eq] at barrier
  linarith [front h n barrier.1,barrier.1,barrier.2]

#print axioms shorten
#print axioms enter
#print axioms localBound
#print axioms front
#print axioms parity
end
end Periodic.EvenBound
