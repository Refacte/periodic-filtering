import Envelope117
import Onset115

namespace Filter117.Assembly
open Filter117.Envelope Filter115.Onset
variable {N : ℕ}
abbrev Head (N : ℕ) := {a : ℕ // 225 ≤ a ∧ a < N}
abbrev Tail (N : ℕ) := {a : ℕ // N ≤ a}
def strict (j : Head N) : Bool := decide (225 < j.val)

noncomputable def series (m x : Head N → ℝ) (d z : Tail N → ℝ) (n : ℕ) : ℝ :=
  if h : 225 ≤ n-4 ∧ n-4 < N then
    let j : Head N := ⟨n-4,h⟩
    if 225 < n-4 then m j + x j else -(m j + x j)
  else if ht : N ≤ n-4 then d ⟨n-4,ht⟩ + z ⟨n-4,ht⟩ else 0

theorem split_at (hN : 225 < N) (m x : Head N → ℝ) (d z : Tail N → ℝ) :
    onset230 (series m x d z) ↔
    (∀ j, sign (strict j) (m j + x j)) ∧ ∀ a, 0 < d a + z a := by
  rw [cutoff]
  constructor
  · rintro ⟨first,rest⟩
    have hp : ∀ a : ℕ, 225 < a → 0 < series m x d z (a+4) := by
      intro a ha
      rw [show a+4=230+(a-226) by omega]
      exact rest _
    constructor
    · rintro ⟨a,ha,hh⟩
      by_cases h : 225 < a
      · simpa [series,sign,strict,h,ha,hh] using hp a h
      · have : a = 225 := by omega
        subst a
        simp [series,hN] at first
        simp [sign,strict]
        linarith
    · rintro ⟨a,ha⟩
      simpa [series,ha,not_lt.mpr ha] using hp a (by omega)
  · rintro ⟨head,tail⟩
    constructor
    · have ho := head ⟨225,by omega,hN⟩
      simp [sign,strict] at ho
      simp [series,hN]
      linarith
    · intro i
      have h : 225 < 230+i-4 := by omega
      by_cases e : 230+i-4 < N
      · simpa [series,sign,strict,h,h.le,e] using head ⟨230+i-4,h.le,e⟩
      · simpa [series,e,le_of_not_gt e] using tail ⟨230+i-4,le_of_not_gt e⟩

theorem all_series (hN : 225 < N) (b : Head N → Bool)
    (w : Head N → Tail N → ℝ) (y m : Head N → ℝ) (d e : Tail N → ℝ)
    (hw : ∀ j a, 0 ≤ w j a) (he : ∀ a, 0 ≤ e a)
    (hs : ∀ j, Summable fun a => w j a * e a) :
    (∀ (z : Tail N → ℝ) (x : Head N → ℝ), (∀ a, |z a| ≤ e a) → fits b w y x z →
      onset230 (series m x d z)) ↔
    ((∀ j, sign (strict j) (m j + y j - ∑' a, w j a * e a)) ∧
      ∀ a, e a < d a) := by
  simp_rw [split_at hN]
  exact robust b w y m strict d e hw he hs

#print axioms split_at
#print axioms all_series
end Filter117.Assembly
