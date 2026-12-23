import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Local geometry for the signed recurrence for arbitrary mixtures, adapted from Geometry67.
The formulas use a unit short gap and a length-two long gap. The displacement
and slope changes below are the polynomial expressions for a constant second
derivative of one, reversed to minus one between the switches. They certify
the local algebra. Calibration of the secants and the infinite optimization
remain separate analytic arguments.
-/

namespace Filter71.Gap
noncomputable section
set_option maxHeartbeats 1000000

private theorem square_order {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^2 ≤ b^2 ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! k
    nlinarith only [h, mul_pos (sub_pos.mpr k) (show 0 < a+b by linarith)]
  · intro h
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha hb)]

/-- A negative first run ending at p, followed by positive curvature. -/
theorem initial {t : ℝ} (lo : -(1/2) ≤ t) (hi : t ≤ 1/2) :
    let p := Real.sqrt (3+2*t)
    let v := 1-(2-p)^2/2
    0 < p ∧ p ≤ 2 ∧ 2*v-2+(2-p)^2 = 0 ∧ v-2+2*(2-p) = -1/2-t := by
  have h : 0 < 3+2*t := by linarith
  have h1 := Real.sqrt_pos.2 h
  have h2 := Real.sq_sqrt h.le
  refine ⟨h1, ?_, ?_, ?_⟩
  · exact (square_order h1.le (show (0:ℝ) ≤ 2 by norm_num)).mp (by linarith)
  · ring
  · linarith only [h2]

/-- The two ends of the allowed slope range for t = -s. -/
def low (s : ℝ) := (1 - Real.sqrt (1-s))^2
def high (s : ℝ) := 2*Real.sqrt s - s

def left (s w : ℝ) := w/(s+w) - (s+w)/4
def right (s w : ℝ) := w/(s+w) + (s+w)/4

theorem short_range {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) :
    0 ≤ low s ∧ low s < s ∧ s < high s ∧ high s ≤ 92/100 := by
  unfold low high
  have a := Real.sq_sqrt (show 0 ≤ 1-s by linarith)
  have b := Real.sq_sqrt hs.le
  have c := Real.sqrt_nonneg (1-s)
  have d := Real.sqrt_nonneg s
  have u : Real.sqrt s ≤ 71/100 := by
    exact (square_order d (by norm_num : (0:ℝ) ≤ 71/100)).mp (by linarith)
  have f : 0 < s*(1-s) := mul_pos hs (by linarith)
  have a' : 1-s < Real.sqrt (1-s) := by
    by_contra! h
    have t := (square_order c (show 0 ≤ 1-s by linarith)).mpr h
    linarith only [t, a, f]
  have b' : s < Real.sqrt s := by
    by_contra! h
    have t := (square_order d hs.le).mpr h
    linarith only [t, b, f]
  exact ⟨sq_nonneg _, by linarith, by linarith,
    by linarith only [u,b,sq_nonneg (Real.sqrt s - 71/100)]⟩

/-- Fitting both switches is equivalent to the closed slope interval.
Both directions are valid at the degenerate endpoint contacts. -/
theorem short_fit {s w : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) (hw : 0 ≤ w) :
    (0 ≤ left s w ∧ left s w < right s w ∧ right s w ≤ 1) ↔
    low s ≤ w ∧ w ≤ high s := by
  have pos : 0 < s+w := by linarith
  have i : 0 ≤ left s w ↔ (s+w)^2 ≤ 4*w := by
    unfold left
    rw [sub_nonneg, le_div_iff₀ pos]
    constructor <;> intro h <;> linarith
  have k : right s w ≤ 1 ↔ (s+w)^2 ≤ 4*s := by
    unfold right
    rw [← le_sub_iff_add_le, div_le_iff₀ pos]
    constructor <;> intro h <;> linarith
  have ik : left s w < right s w := by
    unfold left right
    linarith
  have b : (s+w)^2 ≤ 4*s ↔ w ≤ high s := by
    unfold high
    have t := square_order pos.le (show 0 ≤ 2*Real.sqrt s by linarith [Real.sqrt_nonneg s])
    rw [mul_pow, Real.sq_sqrt hs.le] at t
    norm_num at t
    rw [t]
    constructor <;> intro h <;> linarith
  have a : w ≤ high s → ((s+w)^2 ≤ 4*w ↔ low s ≤ w) := by
    intro h
    have u := (short_range hs hs').2.2.2
    have t := square_order (show 0 ≤ 2-s-w by linarith)
      (show 0 ≤ 2*Real.sqrt (1-s) by linarith [Real.sqrt_nonneg (1-s)])
    rw [mul_pow, Real.sq_sqrt (show 0 ≤ 1-s by linarith)] at t
    unfold low
    have m := Real.sq_sqrt (show 0 ≤ 1-s by linarith)
    constructor
    · intro z
      have v := t.mp (by linarith)
      linarith only [v,m]
    · intro z
      have v := t.mpr (by linarith only [m,z])
      linarith only [v]
  rw [i, k, b]
  exact ⟨fun h => ⟨(a h.2.2).mp h.1, h.2.2⟩,
    fun h => ⟨(a h.2).mpr h.1, ik, h.2⟩⟩

theorem short_motion {s w : ℝ} (hs : 0 < s) (hw : 0 ≤ w) :
    let i := left s w
    let k := right s w
    (-1/2+s)+1-2*(k-i) = 1/2-w ∧
      (-1/2+s)+1/2-(1-i)^2+(1-k)^2 = 0 := by
  have h := div_mul_cancel₀ w (show s+w ≠ 0 by linarith)
  dsimp [left, right]
  constructor
  · ring
  · linarith only [h]

/-- Slope and depression data for the following length-two gap. -/
def branch (w d : ℝ) : Prop :=
  (0 ≤ w ∧ w ≤ 1/2 ∧ d = w) ∨ (0 ≤ w ∧ w ≤ 92/100 ∧ d = 0)

def cap (w d : ℝ) := Real.sqrt (12-8*w-4*d) - 3 + w
def width2 (w e : ℝ) := 3-w+e
def a (w d e : ℝ) := (3+d+2*e)/width2 w e - width2 w e/4
def b (w d e : ℝ) := (3+d+2*e)/width2 w e + width2 w e/4

theorem short_to_long {s w : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2)
    (hw : low s ≤ w) (hw' : w ≤ high s) : branch w 0 :=
  Or.inr ⟨le_trans (short_range hs hs').1 hw,
    le_trans hw' (short_range hs hs').2.2.2, rfl⟩

private theorem domain {w d : ℝ} (h : branch w d) :
    0 ≤ w ∧ w ≤ 92/100 ∧ 0 ≤ d ∧ 0 < 12-8*w-4*d := by
  rcases h with ⟨u,v,rfl⟩ | ⟨u,v,rfl⟩
  · exact ⟨u,by linarith,u,by linarith⟩
  · exact ⟨u,v,le_rfl,by linarith⟩

theorem cap_lower {w d : ℝ} (h : branch w d) : -(1/2) < cap w d := by
  obtain ⟨hw,hw',_,hr⟩ := domain h
  have n : (250/100-w)^2 < 12-8*w-4*d := by
    have t := mul_nonneg hw (sub_nonneg.mpr hw')
    rcases h with ⟨_,v,rfl⟩ | ⟨_,v,rfl⟩ <;> linarith
  unfold cap
  by_contra! z
  have k := (square_order (Real.sqrt_nonneg (12-8*w-4*d))
    (show 0 ≤ 250/100-w by linarith)).mpr (by linarith)
  rw [Real.sq_sqrt hr.le] at k
  exact (not_le.mpr n) k

theorem long_width {w d e : ℝ} (h : branch w d) (he : -(1/2) ≤ e) :
    79/50 ≤ width2 w e := by
  unfold width2
  linarith only [he, (domain h).2.1]

private theorem right_deficit {w d e : ℝ} (hn : 0 < width2 w e) :
    (2 - b w d e)*(4 * width2 w e) = 12-8*w-4*d-(width2 w e)^2 := by
  have k := div_mul_cancel₀ (3+d+2*e) hn.ne'
  unfold b
  unfold width2 at k ⊢
  linarith only [k]

theorem long_cutoff {w d e : ℝ} (h : branch w d) (he : -(1/2) ≤ e) :
    b w d e ≤ 2 ↔ e ≤ cap w d := by
  have hz := (domain h).2.2.2
  have hn : 0 < width2 w e := by linarith [long_width h he]
  have h4 : 0 < 4*width2 w e := by linarith
  have ident := right_deficit (d := d) hn
  have r := square_order hn.le (Real.sqrt_nonneg (12-8*w-4*d))
  rw [Real.sq_sqrt hz.le] at r
  unfold cap
  constructor
  · intro m
    have a' := mul_nonneg (sub_nonneg.mpr m) h4.le
    have z := r.mp (by linarith only [ident,a'])
    unfold width2 at z
    linarith only [z]
  · intro m
    have z := r.mpr (by unfold width2; linarith only [m])
    by_contra! bad
    have a' := mul_neg_of_neg_of_pos (sub_neg.mpr bad) h4
    linarith only [a',z,ident]

theorem long_fit {w d e : ℝ} (h : branch w d) (he : -(1/2) ≤ e)
    (he' : e ≤ 1/2) (hc : e ≤ cap w d) :
    0 < a w d e ∧ a w d e < b w d e ∧ b w d e ≤ 2 := by
  obtain ⟨hw,_,hd,_⟩ := domain h
  have hn : 0 < width2 w e := by linarith [long_width h he]
  have hr : (3+e)^2 < 4*(3+2*e) := by
    linarith only [he, mul_nonneg (show 0 ≤ e+1/2 by linarith)
      (show 0 ≤ 1/2-e by linarith)]
  have hh := (square_order hn.le (show 0 ≤ 3+e by linarith)).mpr
    (by unfold width2; linarith only [hw])
  refine ⟨?_, ?_, (long_cutoff h he).mpr hc⟩
  · unfold a
    rw [sub_pos, lt_div_iff₀ hn]
    linarith only [hh,hr,hd]
  · unfold a b
    linarith only [hn]

theorem long_motion {w d e : ℝ} (h : branch w d) (he : -(1/2) ≤ e) :
    (1/2-w)+2-2*(b w d e-a w d e) = -1/2-e ∧
    3-2*w-(2-a w d e)^2+(2-b w d e)^2 = d := by
  have hn : 0 < width2 w e := by linarith [long_width h he]
  have k := div_mul_cancel₀ (3+d+2*e) hn.ne'
  unfold a b
  unfold width2 at k ⊢
  constructor
  · ring
  · linarith only [k]

/-- Clipping produces a valid pair including a possible right endpoint. -/
theorem clipped_fit {w d e : ℝ} (h : branch w d) (he : -(1/2) ≤ e)
    (he' : e ≤ 1/2) :
    let v := min e (cap w d)
    0 < a w d v ∧ a w d v < b w d v ∧ b w d v ≤ 2 :=
  long_fit h (le_min he (cap_lower h).le) (le_trans (min_le_left _ _) he') (min_le_right _ _)

/-- A complementary incoming test with strict height below one rules
out any clipped endpoint. This recovers the original next state. -/
theorem no_clipping {w d e P H : ℝ} (h : branch w d) (he : -(1/2) ≤ e)
    (he' : e ≤ 1/2) (atEnd : b w d (min e (cap w d)) = 2 → P = 1)
    (hp : P ≤ H) (hh : H < 1) :
    e < cap w d ∧ min e (cap w d) = e ∧ b w d e < 2 := by
  have neq : b w d (min e (cap w d)) ≠ 2 := by
    intro z
    linarith only [hp, hh, atEnd z]
  have inner := lt_of_le_of_ne (clipped_fit h he he').2.2 neq
  have hc : e < cap w d := by
    by_contra! hz
    rw [min_eq_right hz] at inner
    have hs := cap_lower h
    have hn : 0 < width2 w (cap w d) := by linarith [long_width h hs.le]
    have k := right_deficit (d := d) hn
    have z : width2 w (cap w d) = Real.sqrt (12-8*w-4*d) := by
      unfold width2 cap
      ring
    rw [z, Real.sq_sqrt (domain h).2.2.2.le] at k
    rw [z] at hn
    linarith only [k, mul_pos (sub_pos.mpr inner) (show 0 < 4*Real.sqrt (12-8*w-4*d) by
      linarith only [hn])]
  rw [min_eq_left hc.le] at inner
  exact ⟨hc,min_eq_left hc.le,inner⟩

/-- A common finite-difference bound for the two switch constructions. -/
private theorem div_drop {x y c : ℝ} (hx : 0 < x) (hxy : x ≤ y) (h : y^2 ≤ 4*c) :
    (y-x)/4 ≤ c/x-c/y := by
  have hy := lt_of_lt_of_le hx hxy
  have h1 := div_mul_cancel₀ c hx.ne'
  have h2 := div_mul_cancel₀ c hy.ne'
  have h3 : x*y ≤ 4*c := by
    linarith only [h,mul_le_mul_of_nonneg_right hxy hy.le]
  by_contra! z
  linarith only [congrArg (fun u : ℝ => u*y) h1, congrArg (fun u : ℝ => u*x) h2,
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr h3),
    mul_lt_mul_of_pos_right z (mul_pos hx hy)]

theorem short_order_w {s u v : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (huv : u ≤ v)
    (hk : right s v ≤ 1) : left s u ≤ left s v ∧ right s u ≤ right s v := by
  have hn : 0 < s+u := by linarith
  have hm : 0 < s+v := by linarith
  unfold right at hk
  rw [← le_sub_iff_add_le, div_le_iff₀ hm] at hk
  have d := div_drop hn (show s+u ≤ s+v by linarith) (show (s+v)^2 ≤ 4*s by linarith)
  have e : ∀ t : ℝ, 0 < s+t → t/(s+t) = 1-s/(s+t) := by
    intro t h
    rw [eq_sub_iff_add_eq, ← add_div, add_comm t, div_self h.ne']
  unfold left right
  rw [e u hn, e v hm]
  constructor <;> linarith only [d,huv]

theorem short_order_s {s t w : ℝ} (hs : 0 < s) (hw : 0 ≤ w) (hst : s ≤ t)
    (hi : 0 ≤ left t w) : left t w ≤ left s w ∧ right t w ≤ right s w := by
  have hn : 0 < s+w := by linarith
  have hm : 0 < t+w := by linarith
  unfold left at hi
  rw [sub_nonneg, le_div_iff₀ hm] at hi
  have d := div_drop hn (show s+w ≤ t+w by linarith) (show (t+w)^2 ≤ 4*w by linarith)
  unfold left right
  constructor <;> linarith only [d,hst]

private theorem center {w d e : ℝ} (hn : 0 < width2 w e) :
    (3+d+2*e)/width2 w e = 2-(3-2*w-d)/width2 w e := by
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hn.ne']
  unfold width2
  ring

/-- Both clipped long switches move to the right as the child increases. -/
theorem long_order_e {w d e f : ℝ} (h : branch w d) (he : -(1/2) ≤ e)
    (hef : e ≤ f) :
    let x := min e (cap w d)
    let y := min f (cap w d)
    a w d x ≤ a w d y ∧ b w d x ≤ b w d y := by
  let x := min e (cap w d)
  let y := min f (cap w d)
  have hx : -(1/2) ≤ x := le_min he (cap_lower h).le
  have hg : width2 w x ≤ width2 w y := by
    unfold width2
    exact add_le_add_right (min_le_min hef le_rfl) _
  have hn : 0 < width2 w x := by linarith [long_width h hx]
  have hm := lt_of_lt_of_le hn hg
  have hst : width2 w y ≤ Real.sqrt (12-8*w-4*d) := by
    have z : y ≤ cap w d := min_le_right _ _
    unfold width2
    unfold cap at z
    linarith only [z]
  have hp := (square_order hm.le (Real.sqrt_nonneg _)).mpr hst
  rw [Real.sq_sqrt (domain h).2.2.2.le] at hp
  have k := div_drop hn hg (show (width2 w y)^2 ≤ 4*(3-2*w-d) by linarith only [hp])
  change a w d x ≤ a w d y ∧ b w d x ≤ b w d y
  unfold a b
  rw [center hn, center hm]
  constructor <;> linarith only [k,hg]

private theorem at_cutoff {w d : ℝ} (h : branch w d) :
    width2 w (cap w d) = Real.sqrt (12-8*w-4*d) ∧ b w d (cap w d) = 2 := by
  have hn : 0 < width2 w (cap w d) := by linarith [long_width h (cap_lower h).le]
  have t : width2 w (cap w d) = Real.sqrt (12-8*w-4*d) := by
    unfold width2 cap
    ring
  have h2 : (width2 w (cap w d))^2 = 12-8*w-4*d := by
    rw [t, Real.sq_sqrt (domain h).2.2.2.le]
  have ident := right_deficit (d := d) hn
  have z : (2-b w d (cap w d))*(4*width2 w (cap w d)) = 0 := by
    linarith only [h2,ident]
  have p := (mul_eq_zero.mp z).resolve_right (show 4*width2 w (cap w d) ≠ 0 by linarith)
  exact ⟨t,by linarith only [p]⟩

/-- Both long switches are nondecreasing along either allowed branch,
including when only the second pair reaches the cutoff. -/
theorem long_order_w {w d v t e : ℝ} (h : branch w d) (g : branch v t)
    (hv : w ≤ v) (ht : d ≤ t) (he : -(1/2) ≤ e) (he' : e ≤ 1/2) :
    let x := min e (cap w d)
    let y := min e (cap v t)
    a w d x ≤ a v t y ∧ b w d x ≤ b v t y := by
  have hn : 0 < width2 w e := by linarith [long_width h he]
  have hm : 0 < width2 v e := by linarith [long_width g he]
  have hmn : width2 v e ≤ width2 w e := by unfold width2; linarith only [hv]
  dsimp only
  by_cases hc : e ≤ cap v t
  · have hc' : e ≤ cap w d := by
      have l := (square_order hm.le (Real.sqrt_nonneg (12-8*v-4*t))).mpr
        (by unfold cap at hc; unfold width2; linarith only [hc])
      rw [Real.sq_sqrt (domain g).2.2.2.le] at l
      have m : (width2 w e)^2 ≤ 12-8*w-4*d := by
        have u := (domain h).1
        have z := mul_nonneg (sub_nonneg.mpr hv)
          (show 0 ≤ 8-width2 v e-width2 w e by unfold width2; linarith only [u,hv,he'])
        unfold width2 at z l ⊢
        linarith only [z,l,ht]
      have j := (square_order hn.le (Real.sqrt_nonneg (12-8*w-4*d))).mp
        (by rw [Real.sq_sqrt (domain h).2.2.2.le]; exact m)
      unfold cap
      unfold width2 at j
      linarith only [j]
    rw [min_eq_left hc, min_eq_left hc']
    have ha := (long_fit h he he' hc').1
    unfold a at ha
    rw [sub_pos, lt_div_iff₀ hn] at ha
    have j := div_drop hm hmn (show (width2 w e)^2 ≤ 4*(3+d+2*e) by linarith only [ha])
    have k := div_le_div_of_nonneg_right (show 3+d+2*e ≤ 3+t+2*e by linarith) hm.le
    unfold a b
    constructor <;> linarith only [j,k,hmn]
  · rw [min_eq_right (le_of_not_ge hc)]
    obtain ⟨h0,h1⟩ := at_cutoff g
    have h2 := (clipped_fit h he he').2.2
    have h3 : width2 v (cap v t) ≤ width2 w (min e (cap w d)) := by
      rcases le_total e (cap w d) with p|p
      · rw [min_eq_left p]
        unfold width2
        linarith only [hv,le_of_not_ge hc]
      · rw [min_eq_right p, h0, (at_cutoff h).1]
        exact Real.sqrt_le_sqrt (by linarith only [hv,ht])
    refine ⟨?_,by linarith only [h1,h2]⟩
    unfold b at h1 h2
    unfold a
    linarith only [h1,h2,h3]

#print axioms initial
#print axioms short_range
#print axioms short_fit
#print axioms short_motion
#print axioms short_to_long
#print axioms cap_lower
#print axioms long_width
#print axioms long_cutoff
#print axioms long_fit
#print axioms long_motion
#print axioms clipped_fit
#print axioms no_clipping
#print axioms short_order_w
#print axioms short_order_s
#print axioms long_order_e
#print axioms long_order_w

end
end Filter71.Gap




