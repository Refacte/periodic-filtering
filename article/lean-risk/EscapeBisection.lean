import EscapeCertificate
namespace Periodic.EscapeBisection
open EscapeOrbit EscapeLimit EscapeBarrier
noncomputable section
set_option maxHeartbeats 900000

/-- A one-sided bound that only uses the current orbit height. -/
theorem height {v : ℝ} {s : ℕ} (hv : 0 ≤ v) (hs : 0 < s) :
    (2:ℝ)^s * G v ≤ Real.log (yval v s / 2 + 1) := by
  have hp := ypos hv hs
  have he := (bounds hv hs).2
  have h : yval v s / 2 * (1+(1+v)/(yval v s)^2) ≤ yval v s / 2 + 1 := by
    have hid : yval v s / 2 * (1+(1+v)/(yval v s)^2) =
        yval v s / 2 + (1+v)/(2*yval v s) := by field_simp
    rw [hid]
    exact add_le_add le_rfl ((div_le_one (by positivity)).mpr (first_floor v hs))
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity)] at hl
  linarith only [he, hl]

/-- The final lower endpoint is positive despite the six-unit correction.
    Only a one-sided condition on lo is required. -/
theorem width {d δ W lo hi : ℝ}
    (hd : d ≤ 1/128) (hδ : 0 < δ) (hscale : δ ≤ d * W) (hW : 0 < W)
    (hhi : W ≤ hi) (hlo : lo-6*δ ≤ (1+128*d)*W) (hgap : hi-lo ≤ δ) :
    let L := (lo-6*δ)/(1+128*d)
    0 < L ∧ L ≤ W ∧ W ≤ hi ∧ hi ≤ (1+256*d)*L := by
  have hd0 : 0 < d := pos_of_mul_pos_left (hδ.trans_le hscale) hW.le
  have hp : 0 < 1+128*d := by positivity
  have hj : 0 < 1-7*d := by linarith
  have hq := hW.trans_le hhi
  let L := (lo-6*δ)/(1+128*d)
  have he : L * (1+128*d) = lo-6*δ := div_mul_cancel₀ _ hp.ne'
  have hm : hi * (1-7*d) ≤ L * (1+128*d) := by
    rw [he]
    linarith only [hgap, hscale, mul_le_mul_of_nonneg_left hhi hd0.le]
  have hL : 0 < L := pos_of_mul_pos_left ((mul_pos hq hj).trans_le hm) hp.le
  refine ⟨hL, (div_le_iff₀ hp).mpr ?_, hhi, (mul_le_mul_iff_left₀ hj).mp ?_⟩
  · linarith only [hlo]
  · have hr : 1+128*d ≤ (1+256*d)*(1-7*d) := by nlinarith
    calc
      _ ≤ L * (1+128*d) := hm
      _ ≤ L * ((1+256*d)*(1-7*d)) := mul_le_mul_of_nonneg_left hr hL.le
      _ = (1+256*d)*L*(1-7*d) := by ring

/-- Conversion of the two terminal oracle inequalities directly to the
    positive relative bracket for the unique nonnegative inverse. -/
theorem certified {p a d δ W lo hi : ℝ}
    (hp : 1 ≤ p) (ha : 1 ≤ a) (hW : 0 < W) (ht : p * G W = a)
    (hd : d ≤ 1/128) (hδ : 0 < δ) (hscale : δ ≤ d * W)
    (h0 : 0 ≤ hi) (hhi : a ≤ p * G hi)
    (hlo : p * G (lo-6*δ) ≤ a+12*d) (hgap : hi-lo ≤ δ) :
    let L := (lo-6*δ)/(1+128*d)
    0 < L ∧ L ≤ W ∧ W ≤ hi ∧ hi ≤ (1+256*d)*L := by
  have hd0 : 0 < d := pos_of_mul_pos_left (hδ.trans_le hscale) hW.le
  apply width hd hδ hscale hW _ _ hgap
  · by_contra! h
    have hg := EscapeCertificate.strict (Set.mem_Ici.mpr h0) (Set.mem_Ici.mpr hW.le) h
    have := mul_lt_mul_of_pos_left hg (show 0 < p by linarith)
    linarith only [this, ht, hhi]
  · exact (EscapeCertificate.upper hp ha hW ht hd0.le hd hlo).trans
      (mul_le_mul_of_nonneg_right (by linarith) hW.le)

#print axioms height
#print axioms width
#print axioms certified
end
end Periodic.EscapeBisection

