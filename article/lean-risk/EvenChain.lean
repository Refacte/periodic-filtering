import EvenStep
namespace Periodic.EvenChain
noncomputable section
open EvenStep
set_option maxHeartbeats 2000000

/-- A half-line contact record. The local input on an odd depression
is the left ratio test and the incoming arc estimate, before applying
the weighted length and parity arguments. -/
structure Data (q X d : ℕ → ℝ) : Prop where
  pos : ∀ j, 0 < q j
  mono : Monotone q
  start : ∃ e : ℝ, e ≤ 0.312 ∧ e*(1-e)^2 ≤ (1-e)*(2*q 0) ∧ X 0=2*e-e^2
  cells : ∀ j, q (j+2) ≤ 1/2400 → Nonempty (Row (q j) (q (j+2)) (X j) (X (j+2)))
  zero : d 1=0
  depth : ∀ j, 0 ≤ d j
  odd : ∀ k, 3 ≤ k → 0 < d k → ∃ t e H : ℝ, t+e ≤ 1 ∧ 0 ≤ e ∧
    t^2+2*e-e^2 ≤ H ∧ H < 0.000729 ∧ 1.75*q (k-3) < H ∧
    X (k-3)+2*t-t^2+e^2 = 1 + 2*d (k-2)

variable {q X d : ℕ → ℝ} (c : Data q X d)
include c

theorem front (n : ℕ) (h : q (2*n) ≤ 1/2400) : X (2*n) ≤ 16*q (2*n) := by
  induction n with
  | zero =>
    rw [mul_zero]
    obtain ⟨e,he,hr,hx⟩ := c.start
    linarith only [EvenShape.origin he (c.pos 0) hr,hx,c.pos 0]
  | succ n ih =>
    rw [Nat.mul_succ] at h ⊢
    obtain ⟨r⟩ := c.cells (2*n) h
    have g := c.mono (show 2*n ≤ 2*n+2 by omega)
    exact small r (c.pos _) g h (ih (g.trans h))

theorem parity {k : ℕ} (h : 0 < d k) : Even k := by
  by_contra hn
  rw [Nat.even_iff] at hn
  have hk : k ≠ 1 := by
    rintro rfl
    linarith only [h,c.zero]
  obtain ⟨t,e,H,hs,he,hg,hb,hr,bal⟩ := c.odd k (by omega) h
  obtain ⟨g,v⟩ := EvenShape.barrier hs he rfl hg hb (c.depth _) hr bal
  have w : k-3=2*((k-3)/2) := by omega
  rw [w] at g v
  linarith only [front c _ g,g,v]

theorem necessary {k : ℕ} {D : ℝ} (hD : 0 ≤ D) (h : D < d k) : Even k :=
  parity c (hD.trans_lt h)

#print axioms front
#print axioms parity
#print axioms necessary
end
end Periodic.EvenChain
