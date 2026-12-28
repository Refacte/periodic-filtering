import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Filter117.Envelope

variable {J T : Type*}

def sign (s : Bool) (x : ℝ) := if s then 0 < x else 0 ≤ x

-- Signed rows have already been oriented in the favorable direction.
theorem box_le (w e z : T → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hz : ∀ a, |z a| ≤ e a)
    (hs : Summable fun a => w a * e a) :
    Summable (fun a => w a * z a) ∧
      (∑' a, w a * z a) ≤ ∑' a, w a * e a := by
  have h : ∀ a, ‖w a * z a‖ ≤ w a * e a := by
    intro a
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hw a)]
    exact mul_le_mul_of_nonneg_left (hz a) (hw a)
  have hsum := Summable.of_norm_bounded hs h
  exact ⟨hsum, hsum.tsum_le_tsum (fun a => (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using h a)) hs⟩

def oriented (b : Bool) (z : T → ℝ) : T → ℝ := if b then -z else z

theorem flip_twice (b : Bool) (z : T → ℝ) : oriented b (oriented b z) = z := by
  cases b <;> simp [oriented]

theorem orient_bound (b : Bool) (z : T → ℝ) (k : T) : |oriented b z k| = |z k| := by
  cases b <;> simp [oriented]

def fits (b : J → Bool) (w : J → T → ℝ) (y x : J → ℝ) (z : T → ℝ) :=
  ∀ j, x j + (∑' a, w j a * oriented (b j) z a) = y j

theorem feasible (b : J → Bool) (w : J → T → ℝ) (y : J → ℝ) (z : T → ℝ) :
    ∃! x, fits b w y x z := by
  refine ⟨fun j => y j - ∑' a, w j a * oriented (b j) z a, fun j => sub_add_cancel _ _, ?_⟩
  intro x h
  funext j
  exact eq_sub_of_add_eq (h j)

theorem robust (b : J → Bool) (w : J → T → ℝ) (y m : J → ℝ) (s : J → Bool)
    (d e : T → ℝ) (hw : ∀ j a, 0 ≤ w j a) (he : ∀ a, 0 ≤ e a)
    (hs : ∀ j, Summable fun a => w j a * e a) :
    (∀ (z : T → ℝ) (x : J → ℝ), (∀ a, |z a| ≤ e a) → fits b w y x z →
     (∀ j, sign (s j) (m j + x j)) ∧ (∀ a, 0 < d a + z a)) ↔
    ((∀ j, sign (s j) (m j + y j - ∑' a, w j a * e a)) ∧
      ∀ a, e a < d a) := by
  constructor
  · intro h
    constructor
    · intro j
      obtain ⟨x,hx,_⟩ := feasible b w y (oriented (b j) e)
      have a := (h _ x (fun k => by rw [orient_bound, abs_of_nonneg (he k)]) hx).1 j
      have f := hx j
      rw [flip_twice] at f
      rwa [← f,← add_assoc,add_sub_cancel_right]
    · obtain ⟨x,hx,_⟩ := feasible b w y (fun a => -e a)
      intro a
      have ha := (h _ x (fun k => by simp [abs_of_nonneg (he k)]) hx).2 a
      linarith
  · rintro ⟨hm,hd⟩ z x hz hx
    constructor
    · intro j
      have h := hm j
      have h1 := hx j
      have h2 := (box_le _ _ (oriented (b j) z) (hw j)
        (fun k => by rw [orient_bound]; exact hz k) (hs j)).2
      cases ha : s j <;> simp [sign, ha] at h ⊢ <;> linarith
    · intro k
      linarith [(abs_le.mp (hz k)).1, hd k]

#print axioms flip_twice
#print axioms orient_bound
#print axioms box_le
#print axioms feasible
#print axioms robust
end Filter117.Envelope
