import InverseBox
import InverseIteration
import MatchedThirtyThree
namespace Periodic.InverseDyadic
open InverseBox InverseIteration Real
noncomputable section
set_option maxHeartbeats 1200000
variable {J p b r : ℕ} {L U a c v t q δ : ℝ}

/-- The interval may extend past the elementary window. Only the true
    phase length must be at least J. -/
theorem interval (hj : 20 ≤ J) (hu : (J:ℝ) ≤ U) (hw : U-L ≤ 2*unit p)
    (hr : unit p ≤ J*unit b/64) (ha : 3 ≤ a) (hc : a ≤ c) (hd : c-a ≤ unit b/64) :
    0 < L ∧ value c L/value a U ≤ 1+unit b := by
  have h0 : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hm : U-L ≤ J*unit b/32 := by linarith only [hw,hr]
  exact ⟨(lower h0 hu hm (unit_le b)).1,
      width h0 hu hm ha hc hd (unit_pos b).le (unit_le b)⟩

theorem physical (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hj : 20 ≤ J)
    (he : EscapeLimit.G v = t/2^J)
    (hl : L ≤ 2*π/√v) (hu : 2*π/√v ≤ U) (hw : U-L ≤ 2*unit p)
    (hr : unit p ≤ J*unit b/64) (ha : 3 ≤ a) (hap : a ≤ π) (hcp : π ≤ c)
    (hd : c-a ≤ unit b/64) :
    0 < value a U ∧ value a U ≤ v ∧ v ≤ value c L ∧ value c L/value a U ≤ 1+unit b := by
  have h9 : 9 ≤ J := by omega
  have hp := (MatchedHit.hit hv ht ht' h9 he).1
  have h := (MatchedThirtyThree.equation_one hv ht ht' h9 he).1
  obtain ⟨hL,hW⟩ := interval hj (h.le.trans hu) hw hr ha (hap.trans hcp) hd
  have hU := (hL.trans_le hl).trans_le hu
  have ha' : 0 < a := by linarith
  have hv0 : value π (2*π/√v) = v := by
    rw [value,div_pow,sq_sqrt hp.le]
    field_simp
    ring
  obtain ⟨h1,h2⟩ := enclosure ha' hL hap hcp hl hu
  rw [hv0] at h1 h2
  exact ⟨by unfold value; positivity,h1,h2,hW⟩

theorem iterate {y : ℕ → ℝ}
    (hv : 0 ≤ v) (ht : 1 ≤ t) (ht' : t ≤ 2) (hj : 20 ≤ J)
    (he : EscapeLimit.G v = t/2^J)
    (hinit : (J:ℝ) ≤ y 0) (hinit' : y 0 ≤ (J:ℝ)+3)
    (hq : 0 ≤ q) (hq' : q ≤ 1/8) (hδ : δ ≤ unit p/16)
    (hs : ∀ i < r, |y (i+1) - 2*π/√v| ≤ q* |y i - 2*π/√v|+δ)
    (hn : q^r ≤ unit p/16)
    (hr : unit p ≤ J*unit b/64) (ha : 3 ≤ a) (hap : a ≤ π) (hcp : π ≤ c)
    (hd : c-a ≤ unit b/64) :
    0 < value a (y r+unit p) ∧ value a (y r+unit p) ≤ v ∧
      v ≤ value c (y r-unit p) ∧
      value c (y r-unit p)/value a (y r+unit p) ≤ 1+unit b := by
  obtain ⟨hl,hu⟩ := MatchedThirtyThree.equation_one hv ht ht' (by omega) he
  have h0 : |y 0 - 2*π/√v| ≤ 3 :=
    abs_le.mpr ⟨by linarith only [hu,hinit],by linarith only [hl,hinit']⟩
  have h := requested (e := fun i => |y i-2*π/√v|) hq hq' hδ h0 hs hn
  obtain ⟨h1,h2⟩ := abs_le.mp h
  exact physical hv ht ht' hj he (by linarith only [h2]) (by linarith only [h1])
    (by linarith) hr ha hap hcp hd

#print axioms interval
#print axioms physical
#print axioms iterate
end
end Periodic.InverseDyadic

