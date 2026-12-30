import PoleDrop
namespace Periodic.PoleBlock
noncomputable section
set_option maxHeartbeats 2200000
variable {w x y z d e : ℝ}

theorem transfer (hw : 0 < w) (hb : w ≤ 1/2048)
    {i j : ℕ} (h : 4*i+1 ≤ j) (_hn : 0 ≤ y)
    (hx : x ≤ w^j) (hd : d ≤ w^j) (hy : y^4 ≤ 625*(x+d)) : y ≤ w^i := by
  have he : w^j ≤ w^(4*i+1) := pow_le_pow_of_le_one hw.le (by linarith) h
  rw [pow_succ,mul_comm 4 i,pow_mul] at he
  have h' : y^4 ≤ (w^i)^4 := by
    linarith only [hx,hd,hy,he,show 0 ≤ (w^i)^4 by positivity,mul_le_mul_of_nonneg_left hb (show 0 ≤ (w^i)^4 by positivity)]
  by_contra! hh
  exact (not_lt.mpr h') (pow_lt_pow_left₀ hh (by positivity) (by decide))

theorem cost (hw : 0 < w) (hb : w ≤ 1/2048)
    {i j : ℕ} (h : i+1 ≤ j) (hx : x ≤ w^j) (hz : w^i ≤ x+d) : w^(i+1) ≤ d := by
  have he := pow_le_pow_of_le_one hw.le (show w ≤ 1 by linarith) h
  rw [pow_succ] at he ⊢
  linarith only [hx,he,hz,show 0 ≤ w^i by positivity,mul_le_mul_of_nonneg_left hb (show 0 ≤ w^i by positivity)]

theorem enter (hw : 0 < w) (hb : w ≤ 1/2048)
    (hx : x ≤ (w^256)^26) (hd : d ≤ w^1000)
    (hy : 0 ≤ y) (ht : y^4 ≤ 625*(x+d)) : y ≤ w^240 := by
  apply transfer hw hb (j:=1000) (by decide) hy _ hd ht
  rw [← pow_mul] at hx
  exact hx.trans (pow_le_pow_of_le_one hw.le (by linarith) (by decide))

/-- Both distinct lags are essential with explicit positive margins. -/
theorem block (hw : 0 < w) (hb : w ≤ 1/2048) (hx : x ≤ w^240)
    (hd : d ≤ w^108) (hy : 0 ≤ y) (ht : y^4 ≤ 625*(x+d))
    (hz : w^194 ≤ x+d) (he : w^11 ≤ y+e) :
    w^195 ≤ d ∧ w^12 ≤ e ∧ y ≤ w^26 := by
  have h := transfer hw hb (i:=26) (j:=108) (by decide) hy
    (hx.trans (pow_le_pow_of_le_one hw.le (by linarith) (by decide))) hd ht
  exact ⟨cost hw hb (i:=194) (by decide) hx hz,
    cost hw hb (i:=11) (by decide) h he,h⟩

#print axioms transfer
#print axioms cost
#print axioms enter
#print axioms block
end
end Periodic.PoleBlock
