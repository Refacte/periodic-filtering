import EscapeBisection
namespace Periodic.EscapeBisect
noncomputable section
set_option maxHeartbeats 1000000
variable {W d δ : ℝ}

/-- Search on [a,a+2^n]. The right endpoint at termination is one unit above
the returned integer. A positive test assigns the midpoint to the upper side. -/
def left (test : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, a => a
  | n+1, a =>
    let m := a+2^n
    if test m then left test n a else left test n m

theorem midpoint (a n : ℕ) : (a+(a+2^(n+1)))/2 = a+2^n := by
  rw [pow_succ]
  omega

/-- The two endpoint predicates may overlap and the tests may be nonmonotone. -/
theorem retain (test : ℕ → Bool) (L U : ℕ → Prop)
    (valid : ∀ v, if test v then U v else L v)
    (n a : ℕ) (ha : L a) (hb : U (a+2^n)) :
    L (left test n a) ∧ U (left test n a + 1) := by
  induction n generalizing a with
  | zero => simpa [left] using And.intro ha hb
  | succ n ih =>
    rw [left]
    have hm := valid (a+2^n)
    by_cases h : test (a+2^n) = true
    · rw [if_pos h] at hm ⊢
      exact ih a ha hm
    · rw [if_neg h] at hm ⊢
      rw [pow_succ] at hb
      exact ih _ hm (by rwa [show a+2^n+2^n = a+2^n*2 by omega])

def output (test : ℕ → Bool) (n : ℕ) (δ d : ℝ) : ℝ × ℝ :=
  let i := left test n 0
  ((i*δ-6*δ)/(1+128*d), ((i:ℝ)+1)*δ)

theorem bracket (test : ℕ → Bool) (n : ℕ) (hd : d ≤ 1/128)
    (hδ : 0 < δ) (hscale : δ ≤ d*W) (hW : 0 < W)
    (hinit : W ≤ 2^n*δ)
    (valid : ∀ v : ℕ, if test v then W ≤ v*δ else v*δ-6*δ ≤ (1+128*d)*W) :
    let b := output test n δ d
    0 < b.1 ∧ b.1 ≤ W ∧ W ≤ b.2 ∧ b.2 ≤ (1+256*d)*b.1 := by
  have hd0 : 0 < d := pos_of_mul_pos_left (hδ.trans_le hscale) hW.le
  obtain ⟨a,c⟩ := retain test
    (fun v => v*δ-6*δ ≤ (1+128*d)*W) (fun v => W ≤ v*δ) valid n 0
    (by simp only [Nat.cast_zero]; nlinarith)
    (by push_cast; simpa using hinit)
  push_cast at c
  have hgap : ((left test n 0:ℝ)+1)*δ - (left test n 0:ℝ)*δ ≤ δ := by linarith
  exact EscapeBisection.width hd hδ hscale hW c a hgap

#print axioms midpoint
#print axioms retain
#print axioms bracket
end
end Periodic.EscapeBisect
