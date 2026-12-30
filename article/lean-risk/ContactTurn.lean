import LogBound
namespace Periodic.ContactTurn
noncomputable section
open LogStrip
set_option maxHeartbeats 2200000

theorem compareLeft {p q C D l k : ℝ} (step : p < q)
    (left : C + (p-1/2)*l ≤ D + (p-1/2)*k)
    (right : D + (q-1/2)*k ≤ C + (q-1/2)*l) :
    k ≤ l := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr step)
  linarith

theorem bindingDepth {a b e f p q : ℝ} (ord : a ≤ b) (hb : b ≤ 1)
    (ha : 0 ≤ a) (mon : f ≤ e) (hf : 0 < f)
    (ea : 2*p = 2*a + a^2 - e^2) (eb : 2*q = 2*b + b^2 - f^2) :
    0 ≤ (a^2-p)-(b^2-q) ∧ (a^2-p)-(b^2-q) ≤ q-p := by
  have h : 0 ≤ (b-a)*(2-(a+b)) :=
    mul_nonneg (by linarith) (by linarith)
  have j := mul_nonneg (sub_nonneg.mpr mon) (add_nonneg (hf.le.trans mon) hf.le)
  constructor
  · linarith
  · nlinarith

theorem binding {p q C D l k z w M y a b e f : ℝ}
    (p0 : 0 < p) (step : p < q)
    (left : C + (p-1/2)*l ≤ D + (p-1/2)*k)
    (right : D + (q-1/2)*k ≤ C + (q-1/2)*l)
    (tap1 : M+2*z-l-y=0) (tap2 : M+2*w-k-y=0)
    (first : k ≤ l → w ≤ z → a ≤ b) (last : w ≤ z → f ≤ e)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hf : 0 < f) (he : e ≤ 0.001)
    (ea : 2*p = 2*a + a^2 - e^2) (eb : 2*q = 2*b + b^2 - f^2)
    (depth : q ≤ b^2) :
    let u := 2*e-e^2+a^2-p
    let v := 2*f-f^2+b^2-q
    0 < v ∧ v ≤ u ∧ gap u v ≤ 0.000003 ∧ gap u v ≤ 0.000003 * gap p q := by
  dsimp
  have hl := compareLeft step left right
  have hz : w ≤ z := by linarith
  have ord := first hl hz
  have mon := last hz
  have sm := mon.trans he
  have d := (bindingDepth ord hb ha mon hf ea eb).1
  have h : 2*f-f^2+b^2-q ≤ 2*e-e^2+a^2-p := by
    linarith [mul_nonneg (sub_nonneg.mpr mon) (show 0 ≤ 2-(e+f) by linarith)]
  obtain ⟨g,t,v⟩ := LogBound.change ord hb step p0 ha ea eb mon hf sm depth
  exact ⟨hf.trans_le v, h, LogBound.active p0 step h hf sm g t v⟩

#print axioms compareLeft
#print axioms bindingDepth
#print axioms binding
end
end Periodic.ContactTurn
