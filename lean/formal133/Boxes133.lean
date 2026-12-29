import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Filter133.Boxes
noncomputable section

def den (r t : ℝ) := 1-(1-r^2)*t
def price (r t u v : ℝ) := t*v-(t*r^2/den r t)*u
def val (r a b : ℝ) :=
  if b ≤ r*a then 0 else if a < r*b then b^2-a^2 else (b-r*a)^2/(1-r^2)

theorem bounds {r t : ℝ} (hr : 0 < r) (hu : r < 1) (ht : 0 ≤ t) (hw : t ≤ 1) :
    0 < den r t ∧ r^2 ≤ den r t ∧ den r t ≤ 1 := by
  unfold den
  have h : 0 ≤ 1-r^2 := by nlinarith
  have ha := mul_nonneg h (sub_nonneg.mpr hw)
  have hb := mul_nonneg h ht
  exact ⟨by nlinarith, by linarith, by linarith⟩

theorem dual_square (r a b t : ℝ) :
    den r t * (b-r*a)^2 - (1-r^2)*t*(den r t*b^2-r^2*a^2) =
      (den r t*b-r*a)^2 := by unfold den; ring

theorem dual_le {r a b t : ℝ} (hr : 0 < r) (hu : r < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (hw : t ≤ 1) : price r t (a^2) (b^2) ≤ val r a b := by
  have ⟨hc,hl,hq⟩ := bounds hr hu ht hw
  have hv : 0 < 1-r^2 := by nlinarith
  have h : den r t * price r t (a^2) (b^2) = t * (den r t*b^2-r^2*a^2) := by
    unfold price
    field_simp
  apply le_of_mul_le_mul_left _ hc
  rw [h]
  unfold val
  split
  · rename_i h₁
    have h₂ : b^2 ≤ (r*a)^2 := by nlinarith
    have h₃ := mul_le_mul_of_nonneg_right hq (sq_nonneg b)
    rw [mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos ht (by nlinarith)
  · split
    · rename_i h₁
      have h₂ : a^2 ≤ (r*b)^2 := by nlinarith
      have h₃ := mul_le_mul_of_nonneg_right hl (sq_nonneg b)
      have h₄ := mul_nonneg (sub_nonneg.mpr hw) (show 0 ≤ den r t*b^2-a^2 by nlinarith)
      unfold den at *
      linarith
    · rw [← mul_div_assoc, le_div_iff₀ hv]
      linarith [dual_square r a b t, sq_nonneg (den r t*b-r*a)]

theorem attained {r a b : ℝ} (hr : 0 < r) (hu : r < 1) (ha : 0 ≤ a) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ price r t (a^2) (b^2) = val r a b := by
  unfold val
  split
  · exact ⟨0, le_rfl, zero_le_one, by simp [price]⟩
  · rename_i h
    have hb := (mul_nonneg hr.le ha).trans_lt (lt_of_not_ge h)
    split
    · refine ⟨1, zero_le_one, le_rfl, ?_⟩
      simp [price, den, hr.ne']
    · rename_i h₁
      let t := (1-r*a/b)/(1-r^2)
      have hv : 0 < 1-r^2 := by nlinarith
      have ht : 0 ≤ t :=
        div_nonneg (sub_nonneg.mpr ((div_le_iff₀ hb).mpr (by linarith))) hv.le
      have hw : t ≤ 1 := by
        have hm := mul_le_mul_of_nonneg_left (le_of_not_gt h₁) hr.le
        apply (div_le_iff₀ hv).mpr
        have hs : r^2 ≤ r*a/b := (le_div_iff₀ hb).mpr (by linarith)
        linarith
      have hh : den r t = r*a/b := by
        unfold den t
        rw [mul_div_cancel₀ _ hv.ne']
        ring
      have hc := (bounds hr hu ht hw).1
      have h₀ : den r t*b-r*a = 0 := by rw [hh, div_mul_cancel₀ _ hb.ne', sub_self]
      refine ⟨t, ht, hw, ?_⟩
      have hd := dual_square r a b t
      rw [h₀, zero_pow (by decide : 2 ≠ 0)] at hd
      apply mul_left_cancel₀ hc.ne'
      rw [← mul_div_assoc, eq_div_iff hv.ne']
      have hx : den r t * price r t (a^2) (b^2) = t * (den r t*b^2-r^2*a^2) := by
        unfold price
        field_simp
      rw [hx]
      linarith

theorem affine_vertex (l h a b x : ℝ) (hx : l ≤ x) (hy : x ≤ h) :
    a*x+b ≤ max (a*l+b) (a*h+b) := by
  rcases le_total 0 a with h₁|h₁
  · exact le_max_of_le_right (add_le_add (mul_le_mul_of_nonneg_left hy h₁) le_rfl)
  · exact le_max_of_le_left (add_le_add (mul_le_mul_of_nonpos_left hx h₁) le_rfl)


open Finset
def path (r x : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ range n, val (r i) (x i) (x (i+1))

def best (r l u : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, y => max (best r l u n (l n) + val (r n) (l n) y)
                    (best r l u n (u n) + val (r n) (u n) y)

theorem choose_edge {a b c x y : ℝ} (ha : 0 ≤ a) (hx : a ≤ x) (hb : x ≤ b) :
    c*x^2+y ≤ max (c*a^2+y) (c*b^2+y) :=
  affine_vertex _ _ _ _ _ (by nlinarith) (by nlinarith)

theorem box_upper (r l u x : ℕ → ℝ) (n : ℕ)
    (hr : ∀ i, 0 < r i) (hu : ∀ i, r i < 1) (hl : ∀ i, 0 ≤ l i)
    (hx : ∀ i, l i ≤ x i) (hy : ∀ i, x i ≤ u i) (A : ℝ) :
    path r x n + A*(x n)^2 ≤
      max (best r l u n (l n) + A*(l n)^2) (best r l u n (u n) + A*(u n)^2) := by
  induction n generalizing A with
  | zero =>
    simpa [path, best] using (choose_edge (c:=A) (y:=0) (hl 0) (hx 0) (hy 0))
  | succ n ih =>
    have hp (i : ℕ) := (hl i).trans (hx i)
    obtain ⟨t,ht,hw,hv⟩ := attained (b:=x (n+1)) (hr n) (hu n) (hp n)
    let d := t*(r n)^2/den (r n) t
    let B := max (best r l u n (l n) + (-d)*(l n)^2) (best r l u n (u n) + (-d)*(u n)^2)
    have hstep (y : ℝ) (h : 0 ≤ y) :
        (A+t)*y^2+B ≤ best r l u (n+1) y + A*y^2 := by
      have e (a : ℝ) (ha : 0 ≤ a) :
          (-d)*a^2+t*y^2 ≤ val (r n) a y := by
        convert dual_le (hr n) (hu n) ha h ht hw using 1
        unfold d price
        ring
      let W := best r l u (n+1) y
      have v₁ : best r l u n (l n) + val (r n) (l n) y ≤ W := le_max_left _ _
      have v₂ : best r l u n (u n) + val (r n) (u n) y ≤ W := le_max_right _ _
      have he : B ≤ W-t*y^2 := max_le (by linarith [e _ (hl n)]) (by linarith [e _ ((hp n).trans (hy n))])
      change (A+t)*y^2+B ≤ W + A*y^2
      linarith
    have e' : path r x n + -d * (x n)^2 ≤ B := ih (-d)
    have e : path r x (n+1) = path r x n + val (r n) (x n) (x (n+1)) := sum_range_succ _ n
    apply le_trans _ ((choose_edge (c:=A+t) (y:=B) (hl (n+1)) (hx (n+1)) (hy (n+1))).trans
      (max_le_max (hstep _ (hl _)) (hstep _ ((hp _).trans (hy _)))))
    change t * (x (n+1))^2 - d * (x n)^2 = _ at hv
    linarith

theorem attain_path (r l u : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    ∃ x : ℕ → ℝ, (∀ i < n, x i = l i ∨ x i = u i) ∧
      x n = y ∧ path r x n = best r l u n y := by
  induction n generalizing y with
  | zero => exact ⟨fun _ => y, by simp, rfl, by simp [path, best]⟩
  | succ n ih =>
    have h : ∃ w, (w = l n ∨ w = u n) ∧
        best r l u n w + val (r n) w y = best r l u (n+1) y := by
      rw [best]
      rcases le_total (best r l u n (l n) + val (r n) (l n) y)
                      (best r l u n (u n) + val (r n) (u n) y) with h|h
      · exact ⟨_, Or.inr rfl, (max_eq_right h).symm⟩
      · exact ⟨_, Or.inl rfl, (max_eq_left h).symm⟩
    obtain ⟨w, hw, he⟩ := h
    obtain ⟨x, hx, hw', he'⟩ := ih w
    let z := fun i => if i ≤ n then x i else y
    have hz : ∀ i ≤ n, z i = x i := fun i hi => if_pos hi
    have hz' : z (n+1) = y := if_neg (by omega)
    refine ⟨z, ?_, hz', ?_⟩
    · intro i hi
      rw [hz i (by omega)]
      by_cases hh : i = n
      · rw [hh, hw']; exact hw
      · exact hx i (by omega)
    · have eq : path r z n = path r x n := by
        apply sum_congr rfl
        intro i hi
        have h₁ := mem_range.mp hi
        rw [hz i (by omega), hz (i+1) (by omega)]
      have e : path r z (n+1) = path r z n + val (r n) (z n) (z (n+1)) := sum_range_succ _ n
      rw [e, eq, he', hz n le_rfl, hw', hz', he]


-- The scalar recurrence applied to nonnegative interval endpoints attains
-- exactly the largest total cost over all independent real choices.
theorem sharp_box (r l u : ℕ → ℝ) (n : ℕ)
    (hr : ∀ i, 0 < r i) (hu : ∀ i, r i < 1) (hl : ∀ i, 0 ≤ l i)
    (hb : ∀ i, l i ≤ u i) :
    IsGreatest {v : ℝ | ∃ x : ℕ → ℝ, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧
      path r x n = v} (max (best r l u n (l n)) (best r l u n (u n))) := by
  constructor
  · have he : ∃ y, (y = l n ∨ y = u n) ∧
        best r l u n y = max (best r l u n (l n)) (best r l u n (u n)) := by
      rcases le_total (best r l u n (l n)) (best r l u n (u n)) with h|h
      · exact ⟨_, Or.inr rfl, (max_eq_right h).symm⟩
      · exact ⟨_, Or.inl rfl, (max_eq_left h).symm⟩
    obtain ⟨y, hy, hv⟩ := he
    obtain ⟨x, hx, hz, hval⟩ := attain_path r l u n y
    let z := fun i => if i ≤ n then x i else l i
    have heq : ∀ i ≤ n, z i = x i := fun i hi => if_pos hi
    refine ⟨z, ?_, ?_⟩
    · intro i
      have h : z i = l i ∨ z i = u i := by
        by_cases hi : i ≤ n
        · rw [heq i hi]
          by_cases hj : i = n
          · rw [hj, hz]; exact hy
          · exact hx i (by omega)
        · exact Or.inl (if_neg hi)
      rcases h with h|h <;> rw [h] <;> simp [hb]
    · rw [← hv, ← hval]
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      rw [heq i (by omega), heq (i+1) (by omega)]
  · rintro v ⟨x, hx, rfl⟩
    simpa using box_upper r l u x n hr hu hl (fun i => (hx i).1) (fun i => (hx i).2) 0

#print axioms sharp_box

#print axioms choose_edge
#print axioms box_upper
#print axioms attain_path

#print axioms bounds
#print axioms dual_square
#print axioms dual_le
#print axioms attained
#print axioms affine_vertex
end
end Filter133.Boxes
