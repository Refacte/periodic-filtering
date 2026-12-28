import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Filter117.FreeHead
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J T : Type*}

theorem support (v z : E) (B : ℝ) (hz : ‖z‖ ≤ B) :
    |⟪v,z⟫| ≤ B*‖v‖ := by
  rw [mul_comm, ← Real.norm_eq_abs]
  exact (norm_inner_le_norm v z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg v))

theorem realizes (v : E) (B t : ℝ) (hb : 0 ≤ B)
    (h : |t| ≤ B*‖v‖) : ∃ z : E, ‖z‖ ≤ B ∧ ⟪v,z⟫ = t := by
  by_cases e : v = 0
  · subst v
    have ht : t = 0 := abs_nonpos_iff.mp (by simpa using h)
    exact ⟨0, by simpa using hb, by simp [ht]⟩
  have hn := norm_pos_iff.mpr e
  refine ⟨(t / ‖v‖^2) • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ‖v‖^2)]
    calc
      _ = |t| / ‖v‖ := by field_simp
      _ ≤ B := (div_le_iff₀ hn).mpr h
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

def agrees (v : J → E) (y x : J → ℝ) (z : E) :=
  ∀ j, x j + ⟪v j,z⟫ = y j

theorem complete_head (v : J → E) (y : J → ℝ) (z : E) :
    ∃! x, agrees v y x z := by
  refine ⟨fun j => y j - ⟪v j,z⟫, fun j => sub_add_cancel _ _, ?_⟩
  intro x hx
  funext j
  exact eq_sub_of_add_eq (hx j)

theorem attainable_head (v : J → E) (y : J → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (j : J) (t : ℝ) :
    (∃ z : E, ∃ x, ‖z‖ ≤ B ∧ agrees v y x z ∧ x j = t) ↔
    |y j - t| ≤ B * ‖v j‖ := by
  constructor
  · rintro ⟨z,x,hz,hx,rfl⟩
    rw [← hx j, add_sub_cancel_left]
    exact support _ _ _ hz
  · intro h
    obtain ⟨z,hz,he⟩ := realizes _ _ _ hb h
    obtain ⟨x,hx,_⟩ := complete_head v y z
    exact ⟨z,x,hz,hx,by linarith [hx j]⟩

def good (strict : Bool) (t : ℝ) : Prop := if strict then 0 < t else 0 ≤ t

theorem universal (v : J → E) (w : T → E) (y m : J → ℝ)
    (d : T → ℝ) (s : J → Bool) (B : ℝ) (hb : 0 ≤ B) :
    (∀ z : E, ∀ x, ‖z‖ ≤ B → agrees v y x z →
      (∀ j, good (s j) (m j + x j)) ∧ (∀ k, 0 < d k + ⟪w k,z⟫)) ↔
    ((∀ j, good (s j) (m j + y j - B*‖v j‖)) ∧
      (∀ k, B*‖w k‖ < d k)) := by
  constructor
  · intro h
    constructor
    · intro j
      obtain ⟨z,x,hz,hx,he⟩ := (attainable_head v y B hb j (y j - B * ‖v j‖)).mpr
        (by rw [sub_sub_cancel,abs_of_nonneg (by positivity)])
      have h' := (h z x hz hx).1 j
      rwa [he, ← add_sub_assoc] at h'
    · intro k
      obtain ⟨z,hz,he⟩ := realizes (w k) B (-(B*‖w k‖)) hb
        (by rw [abs_neg, abs_of_nonneg (by positivity)])
      obtain ⟨x,hx,_⟩ := complete_head v y z
      linarith [(h z x hz hx).2 k]
  · rintro ⟨hm,hd⟩ z x hz hx
    constructor
    · intro j
      have h := hm j
      have h1 := hx j
      have h2 := (abs_le.mp (support (v j) z B hz)).2
      cases he : s j <;> simp [good, he] at h ⊢ <;> linarith
    · intro k
      linarith [(abs_le.mp (support (w k) z B hz)).1, hd k]

#print axioms support
#print axioms realizes
#print axioms complete_head
#print axioms attainable_head
#print axioms universal
end Filter117.FreeHead
