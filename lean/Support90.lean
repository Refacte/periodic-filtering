import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter90.Support90

open Set

/-- The second derivative bound yields a uniform bound on the first
derivative's change to either side of the central probe. -/
theorem slopeChange (g h : ℝ → ℝ) (a b D : ℝ)
    (hab : a < b) (gc : ContinuousOn g (Icc a b))
    (gd : ∀ x ∈ Ioo a b, HasDerivAt g (h x) x)
    (bd : ∀ x ∈ Ioo a b, |h x| ≤ D) :
    |g b - g a| ≤ D * (b - a) := by
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope g h hab gc gd
  rw [← (eq_div_iff (sub_pos.mpr hab).ne').mp he, abs_mul, abs_of_pos (sub_pos.mpr hab)]
  exact mul_le_mul_of_nonneg_right (bd x hx) (sub_nonneg.mpr hab.le)

theorem localChange (g h : ℝ → ℝ) (c b D : ℝ) (hb : 0 < b) (hd : 0 ≤ D)
    (gc : ContinuousOn g (Icc (c-b) (c+b)))
    (gd : ∀ x ∈ Ioo (c-b) (c+b), HasDerivAt g (h x) x)
    (bd : ∀ x ∈ Ioo (c-b) (c+b), |h x| ≤ D)
    (x : ℝ) (hx : x ∈ Icc (c-b) (c+b)) : |g x - g c| ≤ D * b := by
  have hc : c ∈ Icc (c-b) (c+b) := ⟨by linarith, by linarith⟩
  have aux : ∀ a ∈ Icc (c-b) (c+b), ∀ z ∈ Icc (c-b) (c+b),
      a < z → z-a ≤ b → |g z - g a| ≤ D * b := by
    intro a ha z hz haz hab
    have m := Ioo_subset_Ioo ha.1 hz.2
    exact (slopeChange g h a z D haz (gc.mono (Icc_subset_Icc ha.1 hz.2))
      (fun y hy => gd y (m hy)) (fun y hy => bd y (m hy))).trans
      (mul_le_mul_of_nonneg_left hab hd)
  rcases lt_trichotomy x c with hlt | he | hgt
  · rw [abs_sub_comm]
    exact aux x hx c hc hlt (by linarith [hx.1])
  · rw [he, sub_self, abs_zero]
    exact mul_nonneg hd hb.le
  · exact aux c hc x hx hgt (by linarith [hx.2])

/-- A posteriori scaled root test for both physical slopes. No
lower bound on the amplitude is required. -/
theorem enclosingRoot (f g h : ℝ → ℝ) (c b D : ℝ) (hb : 0 < b) (hd : 0 ≤ D)
    (fc : ContinuousOn f (Icc (c-b) (c+b)))
    (fd : ∀ x ∈ Ioo (c-b) (c+b), HasDerivAt f (g x) x)
    (gc : ContinuousOn g (Icc (c-b) (c+b)))
    (gd : ∀ x ∈ Ioo (c-b) (c+b), HasDerivAt g (h x) x)
    (bd : ∀ x ∈ Ioo (c-b) (c+b), |h x| ≤ D)
    (test : |f c| < b * (|g c| - D * b)) :
    ∃! x, x ∈ Icc (c-b) (c+b) ∧ f x = 0 := by
  have hc : c ∈ Icc (c-b) (c+b) := ⟨by linarith, by linarith⟩
  have hab : c-b ≤ c+b := by linarith
  have hg : 0 < |g c| - D*b :=
    pos_of_mul_pos_right ((abs_nonneg _).trans_lt test) hb.le
  have step : ∀ a ∈ Icc (c-b) (c+b), ∀ z ∈ Icc (c-b) (c+b), a < z →
      (z-a)*(|g c|-D*b) ≤ |f z-f a| ∧
      (0 ≤ g c → f a < f z) ∧ (g c ≤ 0 → f z < f a) := by
    intro a ha z hz haz
    have m := Ioo_subset_Ioo ha.1 hz.2
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g haz
      (fc.mono (Icc_subset_Icc ha.1 hz.2)) (fun y hy => fd y (m hy))
    have ht := abs_le.mp (localChange g h c b D hb hd gc gd bd x (Ioo_subset_Icc_self (m hx)))
    have hp := sub_pos.mpr haz
    have eq := (eq_div_iff hp.ne').mp he
    constructor
    · rw [← eq, abs_mul, abs_of_pos hp, mul_comm]
      apply mul_le_mul_of_nonneg_right _ hp.le
      rcases le_total 0 (g c) with hgc | hgc
      · rw [abs_of_nonneg hgc]
        linarith [le_abs_self (g x)]
      · rw [abs_of_nonpos hgc]
        linarith [neg_le_abs (g x)]
    · constructor
      · intro hgc
        rw [abs_of_nonneg hgc] at hg
        have hxp : 0 < g x := by linarith
        linarith [mul_pos hxp hp]
      · intro hgc
        rw [abs_of_nonpos hgc] at hg
        have hxn : g x < 0 := by linarith
        linarith [mul_neg_of_neg_of_pos hxn hp]
  have left := step _ (left_mem_Icc.mpr hab) _ hc (by linarith)
  have right := step _ hc _ (right_mem_Icc.mpr hab) (by linarith)
  rw [show c - (c - b) = b by ring] at left
  rw [show c + b - c = b by ring] at right
  have ex : 0 ∈ f '' Icc (c-b) (c+b) := by
    rcases le_total 0 (g c) with hgc | hgc
    · have lt := left.2.1 hgc
      have rt := right.2.1 hgc
      rw [abs_of_pos (sub_pos.mpr lt)] at left
      rw [abs_of_pos (sub_pos.mpr rt)] at right
      apply intermediate_value_Icc hab fc
      exact ⟨by linarith [le_abs_self (f c)], by linarith [neg_le_abs (f c)]⟩
    · have lt := left.2.2 hgc
      have rt := right.2.2 hgc
      rw [abs_of_neg (sub_neg.mpr lt)] at left
      rw [abs_of_neg (sub_neg.mpr rt)] at right
      apply intermediate_value_Icc' hab fc
      exact ⟨by linarith [le_abs_self (f c)], by linarith [neg_le_abs (f c)]⟩
  obtain ⟨x,hx,hfx⟩ := ex
  refine ⟨x,⟨hx,hfx⟩,?_⟩
  rintro y ⟨hy,hfy⟩
  rcases lt_trichotomy y x with hyx | he | hxy
  · have hz := (step _ hy _ hx hyx).1
    rw [hfx,hfy,sub_self,abs_zero] at hz
    exact False.elim ((mul_pos (sub_pos.mpr hyx) hg).not_ge hz)
  · exact he
  · have hz := (step _ hx _ hy hxy).1
    rw [hfx,hfy,sub_self,abs_zero] at hz
    exact False.elim ((mul_pos (sub_pos.mpr hxy) hg).not_ge hz)


/-- The ten entries of the enlarged stride-two test. Equations start
at the first constrained site, and the multiplier is constant. -/
theorem fourSteps (v c a b e f g h i j k l : ℝ)
    (h0 : e-f = v*(a-b)) (h1 : g-h = v*(e-f))
    (h2 : i-j = v*(g-h)) (h3 : k-l = v*(i-j)) :
    v*a-v*b+(c*v-1)*e+(1-c*v)*f+(c^2*v-c)*g+(c-c^2*v)*h+
    (c^3*v-c^2)*i+(c^2-c^3*v)*j-c^3*k+c^3*l = 0 := by
  linear_combination -h0 - c*h1 - c^2*h2 - c^3*h3

def ceilingPrice (n : ℕ) : ℝ :=
  if n = 1 then 440 else if n ≤ 13 then 266 else if n ≤ 30 then 170
  else if n ≤ 45 then 143 else 120

def floorPrice (n : ℕ) : ℝ :=
  if n = 1 then 530 else if n ≤ 13 then 320 else if n ≤ 30 then 205
  else if n ≤ 45 then 172 else 145

theorem priceSeparation (n : ℕ) :
    6 * ceilingPrice n < 5 * floorPrice n := by
  unfold ceilingPrice floorPrice
  split_ifs <;> norm_num

theorem allBudgets (n : ℕ) (U L : ℝ) (scale : ℝ) (hs : 0 < scale)
    (finiteU : n < 60 → scale * U ≤ ceilingPrice n)
    (finiteL : n < 60 → floorPrice n ≤ scale * L)
    (large : 60 ≤ n → 6*U ≤ 5*L) : 6*U ≤ 5*L := by
  rcases lt_or_ge n 60 with hn | hn
  · apply le_of_mul_le_mul_left _ hs
    linarith only [finiteU hn, finiteL hn, priceSeparation n]
  · exact large hn

#print axioms slopeChange
#print axioms localChange
#print axioms enclosingRoot
#print axioms fourSteps
#print axioms priceSeparation
#print axioms allBudgets

end Filter90.Support90
end
