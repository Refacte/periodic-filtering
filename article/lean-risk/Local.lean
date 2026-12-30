import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Direct local control of the integrated absolute kernel in Lemma 5.
For the regular-cell result see regular. It uses two sign changes and the
short-interval comparison in charge_lower. No second variation of an
absolute-value integral is needed. The assumptions on the physical
density and its scale are explicit inputs. See chord and perturb for
the end cells and the discarded fast density. -/

open MeasureTheory
namespace Periodic.Local
noncomputable section

/- Local -/

def phi (a u : ℝ) := if a = 0 then |u| else min (u^2/a) |u|

theorem phi_pos {a : ℝ} (ha : 0 ≤ a) (u : ℝ) : 0 ≤ phi a u := by
  unfold phi
  split
  · exact abs_nonneg _
  · exact le_min (by positivity) (abs_nonneg _)

theorem phi_abs (a u : ℝ) : phi a u ≤ |u| := by
  unfold phi
  split
  · exact le_rfl
  · exact min_le_right _ _

theorem phi_mono {a u v : ℝ} (ha : 0 ≤ a) (hu : |u| ≤ |v|) : phi a u ≤ phi a v := by
  unfold phi
  split
  · exact hu
  · apply min_le_min _ hu
    apply div_le_div_of_nonneg_right _ ha
    nlinarith [sq_abs u, sq_abs v, abs_nonneg u]

theorem phi_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (u : ℝ) :
    phi b u ≤ phi a u := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa [phi] using phi_abs b u
  have g := h.trans_le hab
  simp only [phi,ne_of_gt g,ne_of_gt h,↓reduceIte]
  exact min_le_min (div_le_div_of_nonneg_left (sq_nonneg u) h hab) le_rfl

theorem phi_double {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2*b) (u : ℝ) :
    phi b u ≤ 2 * phi a u := by
  simp only [phi,ne_of_gt ha,ne_of_gt hb,↓reduceIte]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
  apply min_le_min
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hab (sq_nonneg u)]
  · linarith [abs_nonneg u]

theorem phi_add {a : ℝ} (ha : 0 ≤ a) (u v : ℝ) :
    phi a (u+v) ≤ 4 * phi a u + 2 * |v| := by
  rcases le_total |u| |v| with g|g
  · linarith [phi_abs a (u+v), abs_add_le u v, phi_pos ha u]
  have h : |u+v| ≤ 2 * |u| := by linarith [abs_add_le u v]
  have q : phi a (u+v) ≤ 4 * phi a u := by
    unfold phi
    split
    · linarith [abs_nonneg u]
    · rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
      apply min_le_min
      · rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ ha
        nlinarith [sq_abs (u+v), sq_abs u, abs_nonneg (u+v)]
      · linarith [abs_nonneg u]
  linarith [abs_nonneg v]

theorem phi_linear {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    |u| ≤ 8 * phi a u + a/32 := by
  unfold phi
  split
  · linarith [abs_nonneg u]
  next h =>
    have g : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
    rcases le_total (8 * (u^2/a)) (8 * |u|) with h₁|h₁
    · rw [min_eq_left h₁]
      field_simp
      nlinarith [sq_nonneg (16*|u|-a),sq_abs u]
    · rw [min_eq_right h₁]
      linarith [abs_nonneg u]

theorem phi_small {a : ℝ} (ha : 0 ≤ a) (u : ℝ) :
    |u| ≤ phi a u + a := by
  unfold phi
  split
  · linarith
  next h =>
    have g : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
    rcases le_total (u^2/a) |u| with h₁|h₁
    · rw [min_eq_left h₁]
      field_simp
      nlinarith [sq_nonneg (|u|-a),sq_abs u,sq_nonneg u,sq_nonneg a]
    · rw [min_eq_right h₁]
      linarith

/-- Supporting-plane error, uniform even when a deviation is large. -/
theorem price {a c e : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (he : |e| ≤ c) (u : ℝ) :
    |e*u| ≤ c * phi a u + a*e^2/(4*c) := by
  have g := mul_le_mul_of_nonneg_right he (abs_nonneg u)
  have b : 0 ≤ a*e^2/(4*c) := by positivity
  rw [abs_mul]
  unfold phi
  split
  · linarith
  next h =>
    have p : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
    rcases le_total (u^2/a) |u| with h₁|h₁
    · rw [min_eq_left h₁]
      field_simp
      have w := sq_nonneg (2*c*|u|-a*|e|)
      rw [sub_sq, mul_pow, sq_abs, mul_pow a, sq_abs] at w
      nlinarith [w]
    · rw [min_eq_right h₁]
      linarith

/-- Interior tap. The bound also applies at zero scale and for zero noise. -/
theorem tap {a b c D B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : a ≤ 2*b) (h₂ : c ≤ 2*b) (hD : D ≤ 1/8) (hB : b/2 ≤ B) (u v w : ℝ) :
    D * max (-(B+2*v-u-w)) 0 ≤ 2 * (phi a u + phi b v + phi c w) := by
  apply le_trans (mul_le_mul_of_nonneg_right hD (le_max_right _ _))
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/8)]
  apply max_le
  · linarith [phi_linear ha u,phi_linear hb v,phi_linear hc w,le_abs_self u,
      neg_le_abs v,le_abs_self w,phi_pos ha u,phi_pos hc w]
  · linarith [phi_pos ha u,phi_pos hb v,phi_pos hc w]

/-- Endpoint/terminal tap with a possibly unfavorable reference.
The additive charge uses only the reference scale and base tap. -/
theorem edge {a b c D B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hD : D ≤ 1/8) (u v w : ℝ) :
    D * max (-(B+2*v-u-w)) 0 ≤
      2 * (phi a u + phi b v + phi c w) + (|B|+a+2*b+c)/8 := by
  apply le_trans (mul_le_mul_of_nonneg_right hD (le_max_right _ _))
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/8)]
  apply max_le
  · linarith [phi_small ha u,phi_small hb v,phi_small hc w,le_abs_self u,neg_le_abs B,
      neg_le_abs v,le_abs_self w,phi_pos ha u,phi_pos hb v,phi_pos hc w]
  · linarith [phi_pos ha u,phi_pos hb v,phi_pos hc w,abs_nonneg B]

/- Arms -/

/-- Distance t along a single side of a zero of the unperturbed kernel.
K and V absorb the sign of the unperturbed kernel on that side. -/
structure Arm (A M d : ℝ) (K V : ℝ → ℝ) : Prop where
  d0 : 1/16 ≤ d
  d1 : d ≤ 1
  kc : Continuous K
  vc : Continuous V
  lower : ∀ t ∈ Set.Icc 0 d, A*t/16 ≤ K t
  upper : ∀ t ∈ Set.Icc 0 d, K t ≤ A*t
  bound : ∀ t ∈ Set.Icc 0 d, |V t| ≤ M
  variation : ∀ t ∈ Set.Icc 0 d, V t - V 0 ≤ 2*M*t

def gap (K V : ℝ → ℝ) (t : ℝ) := |K t + V t| - (K t + V t)
def charge (K V : ℝ → ℝ) (d : ℝ) := ∫ t in (0:ℝ)..d, gap K V t

theorem gap_cont {A M d : ℝ} {K V : ℝ → ℝ} (h : Arm A M d K V) :
    Continuous (gap K V) :=
  (h.kc.add h.vc).abs.sub (h.kc.add h.vc)

theorem charge_nonneg {A M d : ℝ} {K V : ℝ → ℝ} (h : Arm A M d K V) :
    0 ≤ charge K V d := by
  exact intervalIntegral.integral_nonneg (by linarith [h.d0] : 0 ≤ d)
    (fun t _ => sub_nonneg.mpr (le_abs_self _))

theorem charge_split {A M d : ℝ} {K V : ℝ → ℝ} (h : Arm A M d K V) (w : ℝ) :
    charge K V d = (∫ t in (0:ℝ)..w, gap K V t) + ∫ t in w..d, gap K V t :=
  (intervalIntegral.integral_add_adjacent_intervals ((gap_cont h).intervalIntegrable _ _)
    ((gap_cont h).intervalIntegrable _ _)).symm

theorem charge_upper {A M d : ℝ} {K V : ℝ → ℝ} (h : Arm A M d K V)
    (ha : 0 < A) (hm : 0 ≤ M) : charge K V d ≤ 32 * phi A M := by
  let w := min d (16*M/A)
  have hw : 0 ≤ w := le_min (by linarith [h.d0]) (by positivity)
  have hw₁ : w ≤ d := min_le_left _ _
  have hw₂ : w ≤ 16*M/A := min_le_right _ _
  have h₁ : (∫ t in (0:ℝ)..w, gap K V t) ≤ ∫ _t in (0:ℝ)..w, (2*M) := by
    apply intervalIntegral.integral_mono_on hw ((gap_cont h).intervalIntegrable _ _) intervalIntegrable_const
    intro t ht
    have t₀ : t ∈ Set.Icc (0:ℝ) d := ⟨ht.1,ht.2.trans hw₁⟩
    have hk : 0 ≤ K t := le_trans (by have := ht.1; positivity) (h.lower t t₀)
    have hx := abs_add_le (K t) (V t)
    rw [abs_of_nonneg hk] at hx
    unfold gap
    linarith [neg_le_abs (V t), h.bound t t₀]
  have h₂ : (∫ t in w..d, gap K V t) ≤ ∫ _t in w..d, (0:ℝ) := by
    rcases eq_or_lt_of_le hw₁ with ht|ht
    · rw [ht]; simp
    have he : w = 16*M/A := min_eq_right (le_of_not_ge fun hle =>
      ht.ne (min_eq_left hle))
    apply intervalIntegral.integral_mono_on hw₁ ((gap_cont h).intervalIntegrable _ _) intervalIntegrable_const
    intro t ht'
    have t₀ : t ∈ Set.Icc (0:ℝ) d := ⟨hw.trans ht'.1,ht'.2⟩
    have z := (div_le_iff₀ ha).1 (he ▸ ht'.1 : 16*M/A ≤ t)
    have hk : 0 ≤ K t + V t := by linarith [h.lower t t₀, h.bound t t₀, neg_le_abs (V t)]
    simp [gap,abs_of_nonneg hk]
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h₁
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_zero] at h₂
  rw [charge_split h w]
  simp only [phi,ne_of_gt ha,↓reduceIte,abs_of_nonneg hm]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 32)]
  apply le_min
  · have b := mul_le_mul_of_nonneg_right hw₂ (by positivity : 0 ≤ 2*M)
    rw [show (16*M/A)*(2*M) = 32*(M^2/A) by ring] at b
    linarith
  · linarith [mul_le_mul_of_nonneg_right (hw₁.trans h.d1) (by positivity : 0 ≤ 2*M)]

theorem charge_lower {A M d : ℝ} {K V : ℝ → ℝ} (h : Arm A M d K V)
    (ha : 0 < A) (hm : 0 ≤ M) (hv : V 0 ≤ -(2*M/5)) :
    3/128 * phi A M ≤ charge K V d := by
  let w := min 1 (M/A)/16
  have hw : 0 ≤ w := by unfold w; positivity
  have hw₁ : w ≤ 1/16 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hw₂ : w ≤ M/A/16 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hwd := hw₁.trans h.d0
  have h₁ : (∫ _t in (0:ℝ)..w, 3*M/8) ≤ ∫ t in (0:ℝ)..w, gap K V t := by
    apply intervalIntegral.integral_mono_on hw intervalIntegrable_const ((gap_cont h).intervalIntegrable _ _)
    intro t ht
    have t₀ : t ∈ Set.Icc (0:ℝ) d := ⟨ht.1,ht.2.trans hwd⟩
    have z := (le_div_iff₀ ha).1 (show 16*t ≤ M/A by linarith [ht.2])
    have z₁ := mul_le_mul_of_nonneg_left (ht.2.trans hw₁) hm
    unfold gap
    linarith [h.upper t t₀,h.variation t t₀,neg_le_abs (K t + V t)]
  have h₂ : 0 ≤ ∫ t in w..d, gap K V t :=
    intervalIntegral.integral_nonneg hwd (fun t _ => sub_nonneg.mpr (le_abs_self _))
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h₁
  have hh : w * (3*M/8) = 3/128 * phi A M := by
    rw [show w * (3*M/8) = 3/128 * (min 1 (M/A) * M) by unfold w; ring,
      min_mul_of_nonneg _ _ hm,one_mul,show M/A*M=M^2/A by ring,min_comm]
    simp [phi,ne_of_gt ha,abs_of_nonneg hm]
  rw [charge_split h w,← hh]
  linarith

/- Lobes -/

/-- The divided-difference bounds are the only shape information used. -/
structure Roots (A r s : ℝ) (K : ℝ → ℝ) : Prop where
  level : 0 < A
  r₁ : 1/5 ≤ r
  r₂ : r ≤ 3/10
  s₁ : 7/10 ≤ s
  s₂ : s ≤ 4/5
  regular : Continuous K
  quad : ∀ x ∈ Set.Icc (0:ℝ) 1, ∃ c, 2*A/5 ≤ c ∧ c ≤ A ∧ K x = c*(x-r)*(x-s)

def line (u v x : ℝ) := (1-x)*u+x*v

theorem line_bound {M x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) {u v : ℝ}
    (hu : |u| ≤ M) (hv : |v| ≤ M) : |line u v x| ≤ M := by
  have g : 0 ≤ 1-x := by linarith [hx.2]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_of_nonneg g,abs_of_nonneg hx.1]
  linarith [mul_le_mul_of_nonneg_left hu g, mul_le_mul_of_nonneg_left hv hx.1]

theorem near_left {M x u v : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (3/10)) (hu : |u| = M)
    (hv : |v| ≤ M) : 2*M/5 ≤ |line u v x| := by
  have h₁ := abs_sub_abs_le_abs_sub ((1-x)*u) (-(x*v))
  rw [abs_neg, sub_neg_eq_add,abs_mul,abs_mul,abs_of_nonneg hx.1,hu,
    abs_of_nonneg (by linarith [hx.2] : 0 ≤ 1-x)] at h₁
  unfold line
  linarith [mul_le_mul_of_nonneg_left hv hx.1,
    mul_le_mul_of_nonneg_right hx.2 ((abs_nonneg u).trans hu.le)]

theorem near_right {M x u v : ℝ} (hx : x ∈ Set.Icc (7/10:ℝ) 1) (hu : |u| ≤ M)
    (hv : |v| = M) : 2*M/5 ≤ |line u v x| := by
  rw [show line u v x = line v u (1-x) by unfold line;ring]
  exact near_left ⟨by linarith [hx.2],by linarith [hx.1]⟩ hv hu

theorem slope_arm {A M p d e σ u v : ℝ} {K : ℝ → ℝ}
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hk : Continuous K)
    (he : |e| = 1) (hs : |σ| = 1) (hd : 1/16 ≤ d) (hd' : d ≤ 1)
    (hx : ∀ t ∈ Set.Icc (0:ℝ) d, p+e*t ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) d, σ*K (p+e*t) ∈ Set.Icc (A*t/16) (A*t)) :
    Arm A M d (fun t => σ*K (p+e*t)) (fun t => σ*line u v (p+e*t)) := by
  have hh : Continuous (fun x : ℝ => p+e*x) := continuous_const.add (continuous_const.mul continuous_id')
  refine ⟨hd,hd',continuous_const.mul (hk.comp hh),?_,fun t ht => (hb t ht).1,
    fun t ht => (hb t ht).2,?_,?_⟩
  · exact continuous_const.mul
      (((continuous_const.sub hh).mul continuous_const).add (hh.mul continuous_const))
  · intro t ht
    rw [abs_mul,hs,one_mul]
    exact line_bound (hx t ht) hu hv
  · intro t ht
    have g : |σ*line u v (p+e*t)-σ*line u v (p+e*0)| ≤ 2*M*t := by
      rw [show σ*line u v (p+e*t)-σ*line u v (p+e*0) = σ*e*(v-u)*t by unfold line;ring,
        abs_mul,abs_mul,abs_mul,he,hs,abs_of_nonneg ht.1,one_mul,one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_sub v u]) ht.1
    exact (le_abs_self _).trans g

theorem range_scale {A c t z : ℝ} (ha : 0 < A) (hc : 2*A/5 ≤ c) (hc' : c ≤ A)
    (ht : 0 ≤ t) (hz : 1/5 ≤ z) (hz' : z ≤ 1) :
    c*z*t ∈ Set.Icc (A*t/16) (A*t) := by
  have hcz : 0 ≤ c := by linarith
  constructor
  · rw [show A*t/16=A/16*t by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) ht
  · exact mul_le_mul_of_nonneg_right (by nlinarith) ht

theorem four_arms {A M r s u v : ℝ} {K : ℝ → ℝ} (g : Roots A r s K)
    (hu : |u| ≤ M) (hv : |v| ≤ M) :
    Arm A M r (fun t => K (r-t)) (fun t => line u v (r-t)) ∧
    Arm A M (1/2-r) (fun t => -K (r+t)) (fun t => -line u v (r+t)) ∧
    Arm A M (s-1/2) (fun t => -K (s-t)) (fun t => -line u v (s-t)) ∧
    Arm A M (1-s) (fun t => K (s+t)) (fun t => line u v (s+t)) := by
  have r₁ := g.r₁
  have r₂ := g.r₂
  have s₁ := g.s₁
  have s₂ := g.s₂
  refine ⟨?_,?_,?_,?_⟩
  · have f : ∀ t ∈ Set.Icc (0:ℝ) r, r+(-1)*t ∈ Set.Icc (0:ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have p := slope_arm (A:=A) (p:=r) (d:=r) (e:=-1) (σ:=1) hu hv g.regular (by norm_num) (by norm_num) (by linarith) (by linarith) f
    simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at p
    apply p
    intro t ht
    obtain ⟨c,hc,hc',eq⟩ := g.quad (r-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rw [eq,show c*(r-t-r)*(r-t-s)=c*(s-(r-t))*t by ring]
    exact range_scale g.level hc hc' ht.1 (by linarith [ht.1]) (by linarith [ht.2])
  · have f : ∀ t ∈ Set.Icc (0:ℝ) (1/2-r), r+1*t ∈ Set.Icc (0:ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have p := slope_arm (A:=A) (p:=r) (d:=(1/2-r)) (e:=1) (σ:=-1) hu hv g.regular (by norm_num) (by norm_num) (by linarith) (by linarith) f
    simp only [one_mul,neg_one_mul] at p
    apply p
    intro t ht
    obtain ⟨c,hc,hc',eq⟩ := g.quad (r+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [eq,show -(c*(r+t-r)*(r+t-s))=c*(s-(r+t))*t by ring]
    exact range_scale g.level hc hc' ht.1 (by linarith [ht.2]) (by linarith [ht.1])
  · have f : ∀ t ∈ Set.Icc (0:ℝ) (s-1/2), s+(-1)*t ∈ Set.Icc (0:ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have p := slope_arm (A:=A) (p:=s) (d:=(s-1/2)) (e:=-1) (σ:=-1) hu hv g.regular (by norm_num) (by norm_num) (by linarith) (by linarith) f
    simp only [neg_one_mul,← sub_eq_add_neg] at p
    apply p
    intro t ht
    obtain ⟨c,hc,hc',eq⟩ := g.quad (s-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    rw [eq,show -(c*(s-t-r)*(s-t-s))=c*((s-t)-r)*t by ring]
    exact range_scale g.level hc hc' ht.1 (by linarith [ht.2]) (by linarith [ht.1])
  · have f : ∀ t ∈ Set.Icc (0:ℝ) (1-s), s+1*t ∈ Set.Icc (0:ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have p := slope_arm (A:=A) (p:=s) (d:=(1-s)) (e:=1) (σ:=1) hu hv g.regular (by norm_num) (by norm_num) (by linarith) (by linarith) f
    simp only [one_mul] at p
    apply p
    intro t ht
    obtain ⟨c,hc,hc',eq⟩ := g.quad (s+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [eq,show c*(s+t-r)*(s+t-s)=c*((s+t)-r)*t by ring]
    exact range_scale g.level hc hc' ht.1 (by linarith [ht.1]) (by linarith [ht.2])

/- Defect -/

def deficit (K : ℝ → ℝ) (u v r s : ℝ) :=
    charge (fun t => K (r-t)) (fun t => line u v (r-t)) r +
    charge (fun t => -K (r+t)) (fun t => -line u v (r+t)) (1/2-r) +
    charge (fun t => -K (s-t)) (fun t => -line u v (s-t)) (s-1/2) +
    charge (fun t => K (s+t)) (fun t => line u v (s+t)) (1-s)

theorem two_switches {A r s : ℝ} {K : ℝ → ℝ} (g : Roots A r s K)
    (u v : ℝ) :
    3/128 * phi A (max |u| |v|) ≤ deficit K u v r s ∧
    deficit K u v r s ≤ 128 * phi A (max |u| |v|) := by
  let M := max |u| |v|
  have hu : |u| ≤ M := le_max_left _ _
  have hv : |v| ≤ M := le_max_right _ _
  have hm := (abs_nonneg _).trans hu
  obtain ⟨h₁,h₂,h₃,h₄⟩ := four_arms g hu hv
  unfold deficit
  constructor
  · have b₁ := charge_nonneg h₁
    have b₂ := charge_nonneg h₂
    have b₃ := charge_nonneg h₃
    have b₄ := charge_nonneg h₄
    rcases le_total |v| |u| with p|p
    · have a := near_left (x:=r) ⟨by linarith [g.r₁],g.r₂⟩ (max_eq_left p).symm hv
      rcases le_total (line u v r) 0 with q|q
      · rw [abs_of_nonpos q] at a
        have l := charge_lower h₁ g.level hm (by rw [sub_zero];linarith)
        linarith
      · rw [abs_of_nonneg q] at a
        have l := charge_lower h₂ g.level hm (by rw [add_zero];linarith)
        linarith
    · have a := near_right (x:=s) ⟨g.s₁,by linarith [g.s₂]⟩ hu (max_eq_right p).symm
      rcases le_total (line u v s) 0 with q|q
      · rw [abs_of_nonpos q] at a
        have l := charge_lower h₄ g.level hm (by rw [add_zero];linarith)
        linarith
      · rw [abs_of_nonneg q] at a
        have l := charge_lower h₃ g.level hm (by rw [sub_zero];linarith)
        linarith
  · linarith [charge_upper h₁ g.level hm,charge_upper h₂ g.level hm,
      charge_upper h₃ g.level hm,charge_upper h₄ g.level hm]

theorem deviation {A B r s : ℝ} {K : ℝ → ℝ} (g : Roots A r s K)
    (ha : A ≤ 2*B) (hb : B ≤ 2*A) (u v : ℝ) :
    (phi A u + phi B v)/128 ≤ deficit K u v r s ∧
    deficit K u v r s ≤ 256 * (phi A u + phi B v) := by
  have b : 0 < B := by linarith [g.level]
  have h₁ := phi_double g.level b ha v
  have h₂ := phi_double b g.level hb v
  obtain ⟨p,q⟩ := two_switches g u v
  have a := phi_pos g.level.le u
  have c := phi_pos b.le v
  rcases le_total |v| |u| with l|l
  · have m := phi_mono g.level.le l
    rw [max_eq_left l] at p q
    simp only [phi,sq_abs,abs_abs] at p q h₁ h₂ m a c ⊢
    constructor <;> linarith
  · have m := phi_mono g.level.le l
    rw [max_eq_right l] at p q
    simp only [phi,sq_abs,abs_abs] at p q h₁ h₂ m a c ⊢
    constructor <;> linarith

/- Contact -/

def jet (x : ℝ) := 3*x/32 + (x^3-x)/6
def profile (u x : ℝ) := (x-1/4)*(x-3/4)/2 + u*jet x

theorem jet_quarters : jet (1/4) = (1/4-3/4)/32 ∧ jet (3/4) = (3/4-1/4)/32 := by
  norm_num [jet]

theorem jet_bound {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |jet x| ≤ 1/4 := by
  have h := hx.1
  have g := hx.2
  have h₁ : x^2 ≤ 1 := by nlinarith
  have h₂ : x^3 ≤ x := by nlinarith [mul_le_mul_of_nonneg_right h₁ h]
  have h₃ : 0 ≤ x^3 := by positivity
  rw [abs_le]
  unfold jet
  constructor <;> linarith

theorem jet_linear {x a b : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hab : jet a = (a-b)/32) :
    |jet x - (x-b)/32| ≤ |x-a| := by
  have e : jet x - (x-b)/32 = (x-a)*((x^2+x*a+a^2)/6-5/48) := by
    unfold jet at *
    linarith
  have h₁ := hx.1
  have h₂ := ha.1
  have h₃ := hx.2
  have h₄ := ha.2
  rw [e,abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_left h₃ h₂]

/-- Expansion at either quarter point. Only the value error at the
new root is needed. The two affine perturbations have the same shift. -/
theorem root_shift {x a b u τ : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hab : jet a = (a-b)/32) (hs : 2/5 ≤ |x-b|)
    (hu : u^2 ≤ τ) (ht : τ ≤ 1/16384)
    (he : |(x-a)*(x-b)/2 + u*jet x| ≤ τ) : |x-a+u/16| ≤ 12*τ := by
  have small : |u| ≤ 1/10 := by nlinarith [sq_abs u]
  have A := jet_linear hx ha hab
  let z := x-a+u/16
  have B : |x-a| ≤ |z| + |u|/16 := by
    have k := abs_sub z (u/16)
    rw [show z-u/16=x-a by unfold z;ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<16)] at k
    exact k
  have C : |z*(x-b)/2| ≤ τ + |u| * |x-a| := by
    rw [show z*(x-b)/2 = ((x-a)*(x-b)/2 + u*jet x) - u*(jet x - (x-b)/32) by
      unfold z;ring]
    apply le_trans (abs_sub _ _)
    rw [abs_mul u]
    exact add_le_add he (mul_le_mul_of_nonneg_left A (abs_nonneg _))
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at C
  change |z| ≤ 12*τ
  linarith [mul_le_mul_of_nonneg_left hs (abs_nonneg z),
    mul_le_mul_of_nonneg_left B (abs_nonneg u),
    mul_le_mul_of_nonneg_right small (abs_nonneg z),sq_abs u,sq_nonneg u]

theorem profile_signs {u τ : ℝ} (hu : u^2 ≤ τ) (ht : τ ≤ 1/16384) :
    τ ≤ profile u (1/5) ∧ profile u (3/10) ≤ -τ ∧
    profile u (7/10) ≤ -τ ∧ τ ≤ profile u (4/5) := by
  have a : |u| ≤ 1/128 := by nlinarith [sq_abs u]
  rw [abs_le] at a
  unfold profile jet
  constructor
  · linarith [a.1,a.2]
  constructor
  · linarith [a.1,a.2]
  constructor <;> linarith [a.1,a.2]

/- Secant -/

structure Cell (K D W : ℝ → ℝ) : Prop where
  cont : Continuous K
  slope : Continuous D
  first : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt K (D x) x
  second : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt D (W x) x

theorem rolle {K D : ℝ → ℝ} (hc : Continuous K)
    (hd : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt K (D x) x)
    {a b : ℝ} (hl : 0 ≤ a) (hr : b ≤ 1) (hab : a < b)
    (ha : K a = 0) (hb : K b = 0) : ∃ c ∈ Set.Ioo a b, D c = 0 :=
  exists_hasDerivAt_eq_zero hab hc.continuousOn (ha.trans hb.symm)
    (fun x hx => hd x ⟨hl.trans_lt hx.1,hx.2.trans_le hr⟩)

theorem rolle_twice {K D W : ℝ → ℝ} (g : Cell K D W)
    {a b c : ℝ} (hl : 0 ≤ a) (hr : c ≤ 1) (hab : a < b) (hbc : b < c)
    (ha : K a = 0) (hb : K b = 0) (hc : K c = 0) :
    ∃ x ∈ Set.Ioo (0:ℝ) 1, W x = 0 := by
  obtain ⟨r,hr',er⟩ := rolle g.cont g.first hl (hbc.le.trans hr) hab ha hb
  obtain ⟨s,hs',es⟩ := rolle g.cont g.first (hl.trans hab.le) hr hbc hb hc
  have l := hl.trans hr'.1.le
  have u := hs'.2.le.trans hr
  obtain ⟨x,hx,e⟩ := rolle g.slope g.second l u (hr'.2.trans hs'.1) er es
  exact ⟨x,⟨l.trans_lt hx.1,hx.2.trans_le u⟩,e⟩

theorem remove_quadratic {K D W : ℝ → ℝ} (g : Cell K D W) (c r s : ℝ) :
    Cell (fun t => K t - c*(t-r)*(t-s)) (fun t => D t - (c*(t-s)+c*(t-r)))
      (fun t => W t - 2*c) := by
  have h₁ : Continuous (fun t : ℝ => t-r) := continuous_id'.sub continuous_const
  have h₂ : Continuous (fun t : ℝ => t-s) := continuous_id'.sub continuous_const
  refine ⟨g.cont.sub ((continuous_const.mul h₁).mul h₂),
    g.slope.sub ((continuous_const.mul h₂).add (continuous_const.mul h₁)),?_,?_⟩
  · intro t ht
    have p := ((hasDerivAt_id' t).sub_const r).const_mul c
    have q := (hasDerivAt_id' t).sub_const s
    simpa only [mul_one] using (g.first t ht).sub (p.mul q)
  · intro t ht
    have p := ((hasDerivAt_id' t).sub_const s).const_mul c
    have q := ((hasDerivAt_id' t).sub_const r).const_mul c
    simpa only [mul_one,two_mul] using (g.second t ht).sub (p.add q)

/-- Two roots yield a signed kernel representation at every site.
No third derivative or differentiability at the endpoints is required. -/
theorem divided {K D W : ℝ → ℝ} (g : Cell K D W)
    {r s : ℝ} (hr : 0 ≤ r) (hs : s ≤ 1) (hrs : r < s)
    (kr : K r = 0) (ks : K s = 0) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ y ∈ Set.Ioo (0:ℝ) 1, K x = W y/2*(x-r)*(x-s) := by
  by_cases e : x = r
  · exact ⟨1/2,⟨by norm_num,by norm_num⟩,by simp [e,kr]⟩
  by_cases f : x = s
  · exact ⟨1/2,⟨by norm_num,by norm_num⟩,by simp [f,ks]⟩
  let c := K x / ((x-r)*(x-s))
  let T := fun t => K t - c*(t-r)*(t-s)
  have eq : K x = c*(x-r)*(x-s) := by
    have h := mul_ne_zero (sub_ne_zero.mpr e) (sub_ne_zero.mpr f)
    unfold c
    rw [mul_assoc,div_mul_cancel₀ _ h]
  have e₁ : T r = 0 := by simp [T,kr]
  have e₂ : T s = 0 := by simp [T,ks]
  have e₃ : T x = 0 := sub_eq_zero.mpr eq
  have v := remove_quadratic g c r s
  have p : ∃ y ∈ Set.Ioo (0:ℝ) 1, W y - 2*c = 0 := by
    rcases lt_or_gt_of_ne e with h|h
    · exact rolle_twice v hx.1 hs h hrs e₃ e₁ e₂
    rcases lt_or_gt_of_ne f with l|l
    · exact rolle_twice v hr hs h l e₁ e₃ e₂
    exact rolle_twice v hr hx.2 hrs l e₁ e₂ e₃
  obtain ⟨y,hy,ey⟩ := p
  exact ⟨y,hy,by rw [show W y/2=c by linarith]; exact eq⟩

/- Expansion -/

def slopeJet (x : ℝ) := 3/32 + (3*x^2-1)/6
def slopeProfile (a x : ℝ) := x-1/2+a*slopeJet x

theorem djet (x : ℝ) : HasDerivAt jet (slopeJet x) x := by
  have p := hasDerivAt_id' x
  have h := ((p.const_mul 3).div_const 32).add (((p.pow 3).sub p).div_const 6)
  convert h using 1
  unfold slopeJet
  ring

theorem ddjet (x : ℝ) : HasDerivAt slopeJet x x := by
  have p := hasDerivAt_id' x
  have h := (((((p.pow 2).const_mul 3).sub_const 1).div_const 6).const_add ((3:ℝ)/32))
  convert h using 1
  ring

theorem dprofile (a x : ℝ) : HasDerivAt (profile a) (slopeProfile a x) x := by
  have p := hasDerivAt_id' x
  have h := (((p.sub_const (1/4)).mul (p.sub_const (3/4))).div_const 2).add
    ((djet x).const_mul a)
  convert h using 1
  unfold slopeProfile
  ring

theorem ddprofile (a x : ℝ) : HasDerivAt (slopeProfile a) (1+a*x) x := by
  exact ((hasDerivAt_id' x).sub_const (1/2)).add ((ddjet x).const_mul a)

theorem profile_cell {K D W : ℝ → ℝ} (g : Cell K D W) (A a e : ℝ) :
    Cell (fun x => K x - A*profile a x - e*x)
      (fun x => D x - A*slopeProfile a x - e) (fun x => W x - A*(1+a*x)) := by
  have h : Continuous (profile a) := continuous_iff_continuousAt.2
    fun x => (dprofile a x).continuousAt
  have z : Continuous (slopeProfile a) := continuous_iff_continuousAt.2
    fun x => (ddprofile a x).continuousAt
  refine ⟨(g.cont.sub (continuous_const.mul h)).sub (continuous_const.mul continuous_id'),
    (g.slope.sub (continuous_const.mul z)).sub continuous_const,?_,?_⟩
  · intro t ht
    simpa only [mul_one] using
      ((g.first t ht).sub ((dprofile a t).const_mul A)).sub ((hasDerivAt_id' t).const_mul e)
  · intro t ht
    exact ((g.second t ht).sub ((ddprofile a t).const_mul A)).sub_const e

theorem expansion {A B a τ : ℝ} {K D W : ℝ → ℝ} (g : Cell K D W)
    (h0 : K 0 = 3*A/32) (h1 : K 1 = 3*B/32) (hb : |B-A*(1+a)| ≤ A*τ)
    (hw : ∀ t ∈ Set.Ioo (0:ℝ) 1, |W t-A*(1+a*t)| ≤ A*τ)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |K x - A*profile a x| ≤ A*τ := by
  let e := (3:ℝ)/32 * (B-A*(1+a))
  have h₀ : K 0 - A*profile a 0 - e*0 = 0 := by rw [h0]; unfold profile jet;ring
  have h₁ : K 1 - A*profile a 1 - e*1 = 0 := by rw [h1]; unfold profile jet e;ring
  obtain ⟨y,hy,eq⟩ := divided (profile_cell g A a e) (by norm_num) (by norm_num)
    (by norm_num) h₀ h₁ x hx
  have p := hw y hy
  have z := hx.1
  have z' := hx.2
  have f : |(W y-A*(1+a*y))/2*(x-0)*(x-1)| ≤ A*τ/2 := by
    rw [abs_mul,abs_mul,abs_div,sub_zero,abs_of_nonneg z,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have r : |x-1| ≤ 1 := abs_le.2 ⟨by linarith,by linarith⟩
    exact le_trans (mul_le_of_le_one_right (by positivity) r)
      (le_trans (mul_le_of_le_one_right (by positivity) z') (by linarith))
  have v : |e*x| ≤ 3/32*(A*τ) := by
    rw [abs_mul,abs_of_nonneg z]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg e) z')
    unfold e
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/32)]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)
  have w := abs_sub_abs_le_abs_sub (K x - A*profile a x) (e*x)
  rw [eq] at w
  linarith [abs_nonneg (B-A*(1+a))]

theorem curvature {A a τ y W : ℝ} (ha : 0 < A) (hu : a^2 ≤ τ) (ht : τ ≤ 1/16384)
    (hy : y ∈ Set.Ioo (0:ℝ) 1) (hw : |W-A*(1+a*y)| ≤ A*τ) :
    2*A/5 ≤ W/2 ∧ W/2 ≤ A := by
  have a₁ : |a| ≤ 1/10 := by nlinarith [sq_abs a]
  have w' : |a*y| ≤ 1/10 := by
    rw [abs_mul,abs_of_pos hy.1]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg a) hy.2.le) a₁
  have t₁ := mul_le_mul_of_nonneg_left ht ha.le
  have b₁ := mul_le_mul_of_nonneg_left (abs_le.mp w').1 ha.le
  have b₂ := mul_le_mul_of_nonneg_left (abs_le.mp w').2 ha.le
  constructor <;> linarith [(abs_le.mp hw).1,(abs_le.mp hw).2]

/- Plane -/

def normCell (K : ℝ → ℝ) (u v : ℝ) :=
  ∫ x in (0:ℝ)..1, |K x + line u v x|
def priceL (r s : ℝ) := (1:ℝ)/2 - 2*(s-r) + (s^2-r^2)
def priceR (r s : ℝ) := (1:ℝ)/2 - (s^2-r^2)

theorem split_left (K V : ℝ → ℝ) (p d : ℝ) :
    charge (fun t => K (p-t)) (fun t => V (p-t)) d =
      ∫ x in p-d..p, gap K V x := by
  simpa only [sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a:=0) (b:=d) (gap K V) p)

theorem split_right (K V : ℝ → ℝ) (p d : ℝ) :
    charge (fun t => K (p+t)) (fun t => V (p+t)) d =
      ∫ x in p..p+d, gap K V x := by
  simpa only [add_zero] using
    (intervalIntegral.integral_comp_add_left (a:=0) (b:=d) (gap K V) p)

theorem line_cont (u v : ℝ) : Continuous (line u v) :=
  ((continuous_const.sub continuous_id').mul continuous_const).add
    (continuous_id'.mul continuous_const)

theorem partition {K : ℝ → ℝ} (hk : Continuous K) (u v r s : ℝ) :
    deficit K u v r s =
      normCell K u v - (∫ x in (0:ℝ)..1, K x + line u v x) +
        2*(∫ x in r..s, K x + line u v x) := by
  let V := line u v
  let F := fun x => K x + V x
  let G := fun x => |F x|
  have hc : Continuous F := hk.add (line_cont u v)
  have int (a b : ℝ) : IntervalIntegrable F volume a b := hc.intervalIntegrable _ _
  have iabs (a b : ℝ) : IntervalIntegrable G volume a b := hc.abs.intervalIntegrable _ _
  have neg : gap (fun x => -K x) (fun x => -V x) = fun x => G x + F x := by
    funext x
    dsimp [gap,F,G]
    rw [← neg_add,abs_neg,sub_neg_eq_add]
  have pos : gap K V = fun x => G x - F x := rfl
  unfold deficit
  rw [split_left K V, split_right (fun x => -K x) (fun x => -V x),
    split_left (fun x => -K x) (fun x => -V x), split_right K V]
  rw [sub_self,add_sub_cancel,sub_sub_cancel,add_sub_cancel,neg,pos]
  rw [add_assoc (∫ x in (0:ℝ)..r, G x - F x),
    intervalIntegral.integral_add_adjacent_intervals ((iabs _ _).add (int _ _))
      ((iabs _ _).add (int _ _))]
  rw [intervalIntegral.integral_sub (iabs _ _) (int _ _),
      intervalIntegral.integral_add (iabs _ _) (int _ _),
      intervalIntegral.integral_sub (iabs _ _) (int _ _)]
  change _ = (∫ x in (0:ℝ)..1, G x) - (∫ x in (0:ℝ)..1, F x) + 2*(∫ x in r..s, F x)
  linarith [intervalIntegral.integral_add_adjacent_intervals (iabs 0 r) (iabs r s),
      intervalIntegral.integral_add_adjacent_intervals (iabs 0 s) (iabs s 1),
      intervalIntegral.integral_add_adjacent_intervals (int 0 r) (int r s),
      intervalIntegral.integral_add_adjacent_intervals (int 0 s) (int s 1)]

theorem line_int (u v a b : ℝ) :
    (∫ x in a..b, line u v x) = (b-a)*u + (b^2-a^2)/2*(v-u) := by
  have h : line u v = fun x => u + x*(v-u) := by funext x; unfold line; ring
  have hc : Continuous (fun x : ℝ => x*(v-u)) := continuous_id'.mul continuous_const
  rw [h,intervalIntegral.integral_add (f:=fun _ => u) (g:=fun x => x*(v-u)) intervalIntegrable_const
      (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_mul_const,integral_id]

theorem zero_deficit {A r s : ℝ} {K : ℝ → ℝ} (g : Roots A r s K) :
    deficit K 0 0 r s = 0 := by
  obtain ⟨p,q⟩ := two_switches g 0 0
  simp only [abs_zero,max_self,phi,ne_of_gt g.level,↓reduceIte,
    zero_pow (by decide : 2 ≠ 0),zero_div,min_self] at p q
  linarith

theorem supporting {A r s : ℝ} {K : ℝ → ℝ} (g : Roots A r s K) (u v : ℝ) :
    deficit K u v r s =
      normCell K u v - normCell K 0 0 - priceL r s * u - priceR r s * v := by
  have base := zero_deficit g
  rw [partition g.regular] at base ⊢
  rw [intervalIntegral.integral_add (g.regular.intervalIntegrable _ _)
      ((line_cont _ _).intervalIntegrable _ _), intervalIntegral.integral_add
      (g.regular.intervalIntegrable _ _) ((line_cont _ _).intervalIntegrable _ _),
      line_int, line_int] at base ⊢
  unfold priceL priceR
  linarith

/- Switches -/

theorem contacts {A a τ : ℝ} {K : ℝ → ℝ} (g : Continuous K) (ha : 0 < A)
    (hu : a^2 ≤ τ) (ht : τ ≤ 1/16384)
    (he : ∀ x ∈ Set.Icc (0:ℝ) 1, |K x-A*profile a x| ≤ A*τ) :
    (∃ r ∈ Set.Icc (1/5:ℝ) (3/10), K r = 0) ∧
    (∃ s ∈ Set.Icc (7/10:ℝ) (4/5), K s = 0) := by
  obtain ⟨p,q,z,f⟩ := profile_signs hu ht
  have l₁ : 0 ≤ K (1/5) := by
    have h := (abs_le.mp (he (1/5) ⟨by norm_num,by norm_num⟩)).1
    linarith [mul_le_mul_of_nonneg_left p ha.le]
  have l₂ : K (3/10) ≤ 0 := by
    have h := (abs_le.mp (he (3/10) ⟨by norm_num,by norm_num⟩)).2
    linarith [mul_le_mul_of_nonneg_left q ha.le]
  have h₁ : K (7/10) ≤ 0 := by
    have h := (abs_le.mp (he (7/10) ⟨by norm_num,by norm_num⟩)).2
    linarith [mul_le_mul_of_nonneg_left z ha.le]
  have h₂ : 0 ≤ K (4/5) := by
    have h := (abs_le.mp (he (4/5) ⟨by norm_num,by norm_num⟩)).1
    linarith [mul_le_mul_of_nonneg_left f ha.le]
  exact ⟨intermediate_value_Icc' (show (1/5:ℝ) ≤ 3/10 by norm_num) g.continuousOn ⟨l₂,l₁⟩,
    intermediate_value_Icc (show (7/10:ℝ) ≤ 4/5 by norm_num) g.continuousOn ⟨h₁,h₂⟩⟩

theorem shifted {A a τ r s : ℝ} {K : ℝ → ℝ}
    (p : Roots A r s K) (kr : K r = 0) (ks : K s = 0)
    (hu : a^2 ≤ τ) (ht : τ ≤ 1/16384)
    (he : ∀ x ∈ Set.Icc (0:ℝ) 1, |K x-A*profile a x| ≤ A*τ) :
    |r-1/4+a/16| ≤ 12*τ ∧ |s-3/4+a/16| ≤ 12*τ := by
  have r₀ : r ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [p.r₁],by linarith [p.r₂]⟩
  have s₀ : s ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [p.s₁],by linarith [p.s₂]⟩
  have u := he r r₀
  have v := he s s₀
  rw [kr,zero_sub,abs_neg,abs_mul,abs_of_pos p.level] at u
  rw [ks,zero_sub,abs_neg,abs_mul,abs_of_pos p.level] at v
  have r₁ := (mul_le_mul_iff_right₀ p.level).mp u
  have s₁ := (mul_le_mul_iff_right₀ p.level).mp v
  have a₁ : (1/4:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have b₁ : (3/4:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  constructor
  · exact root_shift r₀ a₁ jet_quarters.1
      (by linarith [p.r₂,neg_le_abs (r-3/4)]) hu ht r₁
  · unfold profile at s₁
    rw [mul_comm (s-1/4) (s-3/4)] at s₁
    exact root_shift s₀ b₁ jet_quarters.2
      (by linarith [p.s₁,le_abs_self (s-1/4)]) hu ht s₁

theorem slopes {A a b τ r s : ℝ} {K : ℝ → ℝ} (p : Roots A r s K)
    (hr : |r-1/4+a/16| ≤ 12*τ) (hs : |s-3/4+a/16| ≤ 12*τ) (hv : |a-b| ≤ τ) :
    |priceL r s + a/16| ≤ 40*τ ∧ |priceR r s - b/16| ≤ 40*τ := by
  let x := r-1/4+a/16
  let y := s-3/4+a/16
  have h0 : 0 ≤ τ := le_trans (abs_nonneg _) hv
  have h₁ : |x-y| ≤ 24*τ := by
    apply le_trans (abs_sub _ _)
    exact le_trans (add_le_add hr hs) (by linarith)
  have h₂ : |(x+y)/2| ≤ 12*τ := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_add_le x y,show |x| ≤ 12*τ from hr,show |y| ≤ 12*τ from hs]
  have v₁ : |2-r-s| ≤ 11/10 := by
    rw [abs_le]
    constructor <;> linarith [p.r₁,p.r₂,p.s₁,p.s₂]
  have v₂ : |r+s| ≤ 11/10 := by
    rw [abs_le]
    constructor <;> linarith [p.r₁,p.r₂,p.s₁,p.s₂]
  have h₃ := mul_le_mul h₁ v₁ (abs_nonneg _) (by positivity)
  have h₄ := mul_le_mul h₁ v₂ (abs_nonneg _) (by positivity)
  rw [←abs_mul] at h₃ h₄
  have L : priceL r s + a/16 = (x+y)/2 + (x-y)*(2-r-s) := by
    unfold priceL x y
    ring
  have R : priceR r s - b/16 = ((x-y)*(r+s) - (x+y)/2) + (a-b)/16 := by
    unfold priceR x y
    ring
  rw [L,R]
  constructor
  · exact le_trans (abs_add_le _ _) (by linarith)
  · apply le_trans (abs_add_le _ _)
    rw [abs_div (a-b),abs_of_pos (by norm_num : (0:ℝ)<16)]
    linarith [abs_sub ((x-y)*(r+s)) ((x+y)/2)]

theorem switches {A B a b τ : ℝ} {K D W : ℝ → ℝ} (g : Cell K D W) (ha : 0 < A)
    (hu : a^2 ≤ τ) (ht : τ ≤ 1/16384) (hv : |a-b| ≤ τ)
    (h0 : K 0 = 3*A/32) (h1 : K 1 = 3*B/32) (hb : |B-A*(1+a)| ≤ A*τ)
    (hw : ∀ t ∈ Set.Ioo (0:ℝ) 1, |W t-A*(1+a*t)| ≤ A*τ) :
    ∃ r s, Roots A r s K ∧ |priceL r s + a/16| ≤ 40*τ ∧ |priceR r s - b/16| ≤ 40*τ := by
  have he := expansion g h0 h1 hb hw
  obtain ⟨⟨r,hr,kr⟩,⟨s,hs,ks⟩⟩ := contacts g.cont ha hu ht he
  have p : Roots A r s K := by
    refine ⟨ha,hr.1,hr.2,hs.1,hs.2,g.cont,?_⟩
    intro x hx
    obtain ⟨y,hy,ey⟩ := divided g (by linarith [hr.1]) (by linarith [hs.2])
      (by linarith [hr.2,hs.1]) kr ks x hx
    obtain ⟨l,u⟩ := curvature ha hu ht hy (hw y hy)
    exact ⟨W y/2,l,u,ey⟩
  obtain ⟨l,u⟩ := shifted p kr ks hu ht he
  exact ⟨r,s,p,slopes p l u hv⟩

/- Regular -/

theorem price_bound {A a τ : ℝ} (ha : 0 ≤ A) (ht : τ ≤ 1/16384)
    (hp : |a| ≤ 40*τ) (u : ℝ) :
    |a*u| ≤ phi A u/256 + 102400*A*τ^2 := by
  have h := price (c:=1/256) ha (by norm_num) (show |a| ≤ 1/256 by linarith) u
  have q : a^2 ≤ 1600*τ^2 := by nlinarith [abs_nonneg a,sq_abs a]
  rw [show A*a^2/(4*(1/256)) = 64*A*a^2 by ring] at h
  linarith [mul_le_mul_of_nonneg_left q ha]

theorem regular {A B a b τ : ℝ} {K D W : ℝ → ℝ} (g : Cell K D W) (ha : 0 < A)
    (h₁ : A ≤ 2*B) (h₂ : B ≤ 2*A)
    (hu : a^2 ≤ τ) (ht : τ ≤ 1/16384) (hv : |a-b| ≤ τ)
    (h0 : K 0 = 3*A/32) (h1 : K 1 = 3*B/32) (hb : |B-A*(1+a)| ≤ A*τ)
    (hw : ∀ t ∈ Set.Ioo (0:ℝ) 1, |W t-A*(1+a*t)| ≤ A*τ) (u v : ℝ) :
    (phi A u + phi B v)/256 - 307200*A*τ^2 ≤
      normCell K u v - normCell K 0 0 - (-a/16)*u + (-b/16)*v ∧
    normCell K u v - normCell K 0 0 - (-a/16)*u + (-b/16)*v ≤
      257*(phi A u + phi B v) + 307200*A*τ^2 := by
  obtain ⟨r,s,p,l,t⟩ := switches g ha hu ht hv h0 h1 hb hw
  obtain ⟨lo,hi⟩ := deviation p h₁ h₂ u v
  have H : 0 ≤ B := by linarith
  have da := abs_le.mp (price_bound ha.le ht l u)
  have db := abs_le.mp (price_bound H ht t v)
  have f := supporting p u v
  have b₂ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg τ)
  constructor
  · linarith [da.1,db.1]
  · linarith [da.2,db.2,phi_pos ha.le u,phi_pos H v]

/- Chord -/

theorem zero_line (K : ℝ → ℝ) :
    normCell K 0 0 = ∫ t in (0:ℝ)..1, |K t| := by simp [normCell,line]

theorem line_lower (u v : ℝ) :
    (|u|+|v|)/4 ≤ ∫ t in (0:ℝ)..1, |line u v t| := by
  have h (a b : ℝ) (p : a ≤ b) :
      |(b-a)*u + (b^2-a^2)/2*(v-u)| ≤ ∫ t in a..b, |line u v t| := by
    rw [← line_int]
    exact intervalIntegral.abs_integral_le_integral_abs p
  have left := h 0 (1/2) (by norm_num)
  have right := h (1/2) 1 (by norm_num)
  have h₁ := abs_sub_abs_le_abs_sub (3/8*u) (-(1/8*v))
  have h₂ := abs_sub_abs_le_abs_sub (3/8*v) (-(1/8*u))
  rw [abs_neg,sub_neg_eq_add,abs_mul,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<3/8),abs_of_pos (by norm_num : (0:ℝ)<1/8)] at h₁ h₂
  rw [show (1/2-0)*u+((1/2)^2-0^2)/2*(v-u) = 3/8*u + 1/8*v by ring] at left
  rw [show (1-1/2)*u+(1^2-(1/2)^2)/2*(v-u) = 3/8*v + 1/8*u by ring] at right
  have hl (a b : ℝ) : IntervalIntegrable (fun t => |line u v t|) volume a b :=
    (line_cont u v).abs.intervalIntegrable _ _
  linarith [intervalIntegral.integral_add_adjacent_intervals (hl 0 (1/2)) (hl (1/2) 1)]

theorem line_upper (u v : ℝ) :
    (∫ t in (0:ℝ)..1, |line u v t|) ≤ |u|+|v| := by
  have h : (∫ t in (0:ℝ)..1, |line u v t|) ≤ ∫ _t in (0:ℝ)..1, |u|+|v| := by
    apply intervalIntegral.integral_mono_on (by norm_num) ((line_cont u v).abs.intervalIntegrable _ _)
      intervalIntegrable_const
    intro t ht
    exact line_bound ht (by linarith [abs_nonneg v]) (by linarith [abs_nonneg u])
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] using h

theorem chord_strong {K : ℝ → ℝ} (hk : Continuous K) (u v : ℝ) :
    (|u|+|v|)/4 - normCell K 0 0 ≤ normCell K u v ∧
      normCell K u v ≤ |u|+|v|+normCell K 0 0 := by
  have h (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
      (e : ∀ t, |f t| ≤ |g t|+|K t|) :
      (∫ t in (0:ℝ)..1, |f t|) ≤ (∫ t in (0:ℝ)..1, |g t|) + normCell K 0 0 := by
    rw [zero_line,← intervalIntegral.integral_add (hg.abs.intervalIntegrable _ _)
      (hk.abs.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on (by norm_num) (hf.abs.intervalIntegrable _ _)
      ((hg.abs.add hk.abs).intervalIntegrable _ _) (fun t _ => e t)
  have hl := line_cont u v
  have hs : Continuous (fun t => K t + line u v t) := hk.add hl
  constructor
  · apply sub_le_iff_le_add.mpr
    apply le_trans (line_lower u v)
    apply h _ _ hl hs
    intro t
    have g := abs_sub_abs_le_abs_sub (line u v t) (-K t)
    rw [sub_neg_eq_add,abs_neg,add_comm] at g
    linarith
  · apply le_trans (h _ _ hs hl (fun t => by
      rw [add_comm (K t)]
      exact abs_add_le _ _))
    exact add_le_add (line_upper u v) le_rfl

theorem perturb {F K : ℝ → ℝ} (hf : Continuous F) (hk : Continuous K) (u v : ℝ) :
    |normCell F u v - normCell K u v| ≤ normCell (fun x => F x - K x) 0 0 := by
  have hs : Continuous (fun t => F t + line u v t) := hf.add (line_cont u v)
  have ht : Continuous (fun t => K t + line u v t) := hk.add (line_cont u v)
  rw [zero_line,normCell,normCell,← intervalIntegral.integral_sub
    (hs.abs.intervalIntegrable _ _) (ht.abs.intervalIntegrable _ _)]
  apply le_trans (intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0:ℝ) ≤ 1))
  have hv : Continuous (fun t => abs (|F t + line u v t| - |K t + line u v t|)) :=
    (hs.abs.sub ht.abs).abs
  apply intervalIntegral.integral_mono_on (by norm_num) (hv.intervalIntegrable _ _)
    ((hf.sub hk).abs.intervalIntegrable _ _)
  intro t _
  have e := abs_sub_abs_le_abs_sub (F t + line u v t) (K t + line u v t)
  have f := abs_sub_abs_le_abs_sub (K t + line u v t) (F t + line u v t)
  rw [add_sub_add_right_eq_sub] at e f
  rw [abs_sub_comm (K t)] at f
  exact abs_le.2 ⟨by linarith,e⟩

theorem chord {K : ℝ → ℝ} (hk : Continuous K) (u v : ℝ) :
    (|u|+|v|)/8 - normCell K 0 0 ≤ normCell K u v ∧
      normCell K u v ≤ |u|+|v|+normCell K 0 0 := by
  obtain ⟨l,r⟩ := chord_strong hk u v
  exact ⟨by linarith [abs_nonneg u,abs_nonneg v],r⟩

theorem left_chord {K : ℝ → ℝ} (hk : Continuous K) (u v : ℝ) :
    |u|/4 - normCell K 0 0 ≤ normCell K u v := by
  linarith [(chord_strong hk u v).1,abs_nonneg v]

#print axioms phi_pos
#print axioms phi_abs
#print axioms phi_mono
#print axioms phi_antitone
#print axioms phi_double
#print axioms phi_add
#print axioms phi_linear
#print axioms phi_small
#print axioms price
#print axioms tap
#print axioms edge
#print axioms gap_cont
#print axioms charge_nonneg
#print axioms charge_split
#print axioms charge_upper
#print axioms charge_lower
#print axioms line_bound
#print axioms near_left
#print axioms near_right
#print axioms slope_arm
#print axioms range_scale
#print axioms four_arms
#print axioms two_switches
#print axioms deviation
#print axioms jet_quarters
#print axioms jet_bound
#print axioms jet_linear
#print axioms root_shift
#print axioms profile_signs
#print axioms rolle
#print axioms rolle_twice
#print axioms remove_quadratic
#print axioms divided
#print axioms djet
#print axioms ddjet
#print axioms dprofile
#print axioms ddprofile
#print axioms profile_cell
#print axioms expansion
#print axioms curvature
#print axioms split_left
#print axioms split_right
#print axioms line_cont
#print axioms partition
#print axioms line_int
#print axioms zero_deficit
#print axioms supporting
#print axioms contacts
#print axioms shifted
#print axioms slopes
#print axioms switches
#print axioms price_bound
#print axioms regular
#print axioms zero_line
#print axioms line_lower
#print axioms line_upper
#print axioms chord_strong
#print axioms perturb
#print axioms chord
#print axioms left_chord
end
end Periodic.Local
