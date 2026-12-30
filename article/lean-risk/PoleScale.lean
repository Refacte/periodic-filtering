import PoleGram

namespace Periodic.PoleScale
noncomputable section
set_option maxHeartbeats 2200000
variable {H T R x b h : ℝ}

/-- The earlier-to-later scale gain follows already from the
leftward moment comparison used in the rank argument. -/
theorem obstruction (hH : 0 ≤ H) (hh : H ≤ 0.0025)
    (hR : 0 ≤ R) (hT : R ≤ T)
    (hx : 0.91 ≤ x) (hl : x ≤ 0.51*(H*R)*(1+4*H*(H*T))) :
    1.75 < H*T := by
  by_contra! hu
  have ha : 0.51*(H*R) ≤ 0.8925 := by linarith only [mul_le_mul_of_nonneg_left hT hH,hu]
  have hn := mul_nonneg hH (hR.trans hT)
  have hb : 1+4*H*(H*T) ≤ 1.0175 := by
    linarith only [mul_le_mul hh hu hn (by norm_num : (0:ℝ) ≤ 0.0025)]
  linarith only [hx,hl,mul_le_mul ha hb (by positivity) (by norm_num)]

theorem ratio (hb : 0 < b) (hb' : b ≤ 0.30) (hH : 0 ≤ H) (hu : H ≤ 0.0025)
    (hT : 1.75 < H*T) (hs : 2*b-b^2 ≤ H ∨ b*(1-b)^2*T ≤ 2) :
    b ≤ 1.16 * H := by
  rcases hs with hs|hs
  · nlinarith only [hs,hH,mul_le_mul_of_nonneg_right hb' hb.le,hb]
  have hg : b * (1-b)^2 * 1.75 ≤ 2*H := by
    have v := mul_le_mul_of_nonneg_left hT.le (show 0 ≤ b*(1-b)^2 by positivity)
    nlinarith only [v,mul_le_mul_of_nonneg_right hs hH]
  have hi : b ≤ 0.006 := by
    have hw : 0.49 ≤ (1-b)^2 := by nlinarith only [hb',sq_nonneg (b-0.30)]
    nlinarith only [mul_le_mul_of_nonneg_left hw hb.le,hg,hu]
  have hw : 0.988 ≤ (1-b)^2 := by nlinarith only [hi,sq_nonneg b]
  nlinarith only [mul_le_mul_of_nonneg_left hw hb.le,hg,hH]

theorem contraction (hb : 0 < b) (hb' : b ≤ 0.30) (hH : 0 ≤ H) (hu : H ≤ 0.0025)
    (hT : 1.75 < H*T) (hs : 2*b-b^2 ≤ H ∨ b*(1-b)^2*T ≤ 2)
    (hh : h ≤ b^4/1.95^2) :
    h ≤ H^4/2 := by
  have he := pow_le_pow_left₀ hb.le (ratio hb hb' hH hu hT hs) 4
  have he' := (le_div_iff₀ (by norm_num : 0 < (1.95:ℝ)^2)).mp hh
  nlinarith only [he,he',show 0 ≤ H^4 by positivity]

def scale : ℕ → ℝ
  | 0 => 1/400
  | n+1 => scale n ^ 4 / 2

theorem two : scale 1 = 1/51200000000 := by norm_num [scale]

theorem three : scale 2 < (73:ℝ)/10^45 := by norm_num [scale]

theorem iterate (U : ℕ → ℝ) (n : ℕ)
    (hU : ∀ j ≤ n, 0 ≤ U j)
    (h₀ : U n ≤ 0.0025)
    (hstep : ∀ j < n, U j ≤ (U (j+1))^4/2) :
    U 0 ≤ scale n := by
  induction n generalizing U with
  | zero =>
    simpa [scale,show (0.0025:ℝ) = 1/400 by norm_num] using h₀
  | succ n ih =>
    have hu := ih (fun j => U (j+1))
      (fun j hj => hU _ (by omega)) h₀ (fun j hj => hstep _ (by omega))
    rw [scale]
    exact (hstep 0 (by omega)).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (hU 1 (by omega)) hu 4) (by norm_num))

theorem decay (n : ℕ) : 0 < scale n ∧ scale n ≤ (1/400:ℝ)^(4^n) := by
  induction n with
  | zero => norm_num [scale]
  | succ n ih =>
    rw [scale,pow_succ (4:ℕ) n, pow_mul]
    exact ⟨div_pos (pow_pos ih.1 _) (by norm_num),
      (div_le_self (pow_nonneg ih.1.le _) (by norm_num)).trans
        (pow_le_pow_left₀ ih.1.le ih.2 4)⟩

/-- For n+1 active sites in temporal order it suffices that the depth
of the first site strictly exceed D and that their scales contract. -/
theorem width {D : ℝ} (U : ℕ → ℝ) (n : ℕ)
    (hU : ∀ j ≤ n, 0 ≤ U j)
    (h₀ : U n ≤ 0.0025)
    (hstep : ∀ j < n, U j ≤ (U (j+1))^4/2)
    (hD : D < U 0) :
    D < scale n ∧ D < (1/400:ℝ)^(4^n) := by
  have h := hD.trans_le (iterate U n hU h₀ hstep)
  exact ⟨h,h.trans_le (decay n).2⟩

#print axioms obstruction
#print axioms ratio
#print axioms contraction
#print axioms two
#print axioms three
#print axioms iterate
#print axioms decay
#print axioms width
end
end Periodic.PoleScale
