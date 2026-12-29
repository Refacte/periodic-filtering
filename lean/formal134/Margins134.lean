import Readings133

open Filter131.Intervals Filter133.Readings
namespace Filter134.Margins
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 0

-- Only the existing six-place endpoints. No new numerical input.
theorem direct_table : ∀ k ∈ band,
    482723*(weight (k : ℤ)*1000001) <
    1000000*margin (k : ℤ) (lo (k+1)) (hi (k-1)) 1000001 := by
  decide +kernel

theorem direct_response {k : ℕ} {x y c u : ℝ} (h : k ∈ band) (hc : 0 < c)
    (hlo : (lo (k+1) : ℝ) ≤ 1000000*x)
    (hhi : 1000000*y ≤ (hi (k-1) : ℝ))
    (hC : 1000000*c ≤ 1000001)
    (hu : gap k x y c - 123/100000000 ≤ u) :
    48272/100000 < u := by
  have hk : 252 ≤ (k : ℤ) := by exact_mod_cast (entry k h).1
  have hb := gap_gt_int (S:=1000000) (P:=482723) (Q:=1000000) (x:=x) (y:=y)
    hk hc (by decide) (by simpa using hlo) (by simpa using hhi) (by simpa using hC)
    (by decide) (by decide) (direct_table k h)
  have hgap : (482723:ℝ)/1000000 < gap k x y c := by simpa using hb
  linarith

theorem reset_response {x y c u : ℝ} (hlo : (lo 323 : ℝ) ≤ 1000000*x)
    (hhi : 1000000*y ≤ (hi 321 : ℝ)) (hc : 1 ≤ c) (hC : 1000000*c ≤ 1000001)
    (hu : centered 322 x c - 1/2*centered 320 y c - 123/100000000 ≤ u) :
    48272/100000 < u := by
  linarith [(last_reset x y c hlo hhi hc hC).2.2]

def group (x y z : ℝ) := ratio 322 * (ratio 320 * x + y) + z

theorem grouped_identity (x y z w c : ℝ) :
    group (gap 318 y x c) (gap 320 z y c) (gap 322 w z c) =
    centered 322 w c - (685377/864025)*centered 316 x c := by
  unfold group gap ratio
  norm_num
  ring

theorem group_endpoints : 17013139 ≤ lo 323 ∧ hi 317 ≤ 19670227 := by
  decide +kernel

theorem group_gap {x y z w c : ℝ} (hc : 0 < c)
    (hlo : (lo 323 : ℝ) ≤ 1000000*w) (hhi : 1000000*x ≤ (hi 317 : ℝ))
    (hC : 1000000*c ≤ 1000001) :
    19725346/100000000 <
      group (gap 318 y x c) (gap 320 z y c) (gap 322 w z c) := by
  have a : (17013139:ℝ) ≤ lo 323 := by exact_mod_cast group_endpoints.1
  have b : (hi 317:ℝ) ≤ 19670227 := by exact_mod_cast group_endpoints.2
  rw [grouped_identity]
  unfold centered
  field_simp
  linarith

theorem grouped_response {x y z w c v₁ v₂ v₃ : ℝ} (hc : 0 < c)
    (hlo : (lo 323 : ℝ) ≤ 1000000*w) (hhi : 1000000*x ≤ (hi 317 : ℝ))
    (hC : 1000000*c ≤ 1000001)
    (h₁ : gap 318 y x c - 123/100000000 ≤ v₁)
    (h₂ : gap 320 z y c - 123/100000000 ≤ v₂)
    (h₃ : gap 322 w z c - 123/100000000 ≤ v₃) :
    19725/100000 < group v₁ v₂ v₃ := by
  have h := group_gap (y:=y) (z:=z) hc hlo hhi hC
  unfold group ratio at h ⊢
  norm_num at h ⊢
  linarith

theorem reserve_table : ∀ k ∈ band, 270 ≤ k → 
    8 * (1000001:ℤ) * ((k:ℤ)-1) * ((k:ℤ)-2) < 226*227*lo (k+1) := by
  decide +kernel

theorem reserve_last : 8 * (1000001:ℤ) * 321 * 320 < 226*227*lo 323 := by
  decide +kernel

theorem reserve {k : ℕ} {x c : ℝ} (hk : 270 ≤ k) (hu : k ≤ 322)
    (hc : 0 < c) (hlo : (lo (k+1) : ℝ) ≤ 1000000*x) (hC : 1000000*c ≤ 1000001) :
    7 < centered k x c := by
  have h : 8 * (1000001:ℤ) * ((k:ℤ)-1) * ((k:ℤ)-2) < 226*227*lo (k+1) := by
    by_cases hs : k = 322
    · subst k; exact reserve_last
    have hb : k ∈ band := by
      apply Finset.mem_image.mpr
      exact ⟨k-252, Finset.mem_range.mpr (by omega), by omega⟩
    exact reserve_table k hb hk
  have hr : 8 * (1000001:ℝ) * ((k:ℝ)-1) * ((k:ℝ)-2) < 226*227*lo (k+1) := by
    exact_mod_cast h
  have he : (270:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : 0 < (k:ℝ)-1 := by linarith
  have h₂ : 0 < (k:ℝ)-2 := by linarith
  have h₃ := mul_le_mul_of_nonneg_right hC (mul_pos h₁ h₂).le
  unfold centered
  rw [lt_sub_iff_add_lt,lt_div_iff₀ (by positivity)]
  linarith only [hr,hlo,h₃]

#print axioms direct_table
#print axioms direct_response
#print axioms reset_response
#print axioms grouped_identity
#print axioms group_endpoints
#print axioms group_gap
#print axioms grouped_response
#print axioms reserve_table
#print axioms reserve_last
#print axioms reserve
end
end Filter134.Margins
