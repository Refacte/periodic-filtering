import CriticalNormalize
import CriticalRoot
namespace Periodic.CriticalProfile
open CriticalChains CriticalLog CriticalMagnitudes CriticalVariation CriticalPrecision
open CriticalEndpoints CriticalNormalize CriticalRoot CriticalTriangle CriticalPolynomial
noncomputable section
set_option maxHeartbeats 1400000
variable {x y t : ℝ} {m M P d : ℕ}

def B (t : ℝ) (P M : ℕ) : ℝ := (CriticalPositive.units t P M : ℝ)/2^P

/-- The arithmetic before the final floor, with the correction polynomial
    evaluated exactly and the scaled logarithm computed by termwise floors. -/
def estimate (m M P : ℕ) (x y : ℝ) : ℝ :=
  2/y - 2/x + logValue (-x/y) P + (poly coeff m y - poly coeff m x) - 2*M - 2

def roundDown (d : ℕ) (z : ℝ) : ℝ := (⌊z * (2^d*16)⌋ : ℝ)/(2^d*16)

def profile (t : ℝ) (d : ℕ) : ℝ :=
  let m := order d
  let M := 32*m
  let P := precision d M
  roundDown d (estimate m M P (CriticalNegative.value P M) (B t P M))

theorem log_part (hx : Band M x) (hy : Band M y) (hx0 : x < 0) (hy0 : 0 < y)
    (m P : ℕ) :
    |estimate m M P x y - paired m M x y| ≤ 5*((P:ℝ)+1)*(1/2^P) := by
  obtain ⟨hl,hu⟩ := range_bound hx hy
  have he : -x/y = |x|/|y| := by rw [abs_of_neg hx0, abs_of_pos hy0]
  have h : estimate m M P x y - paired m M x y =
      logValue (|x|/|y|) P - Real.log (|x|/|y|) := by
    unfold estimate paired corrected D
    rw [he, Real.log_div (abs_pos.mpr hx0.ne).ne' (abs_pos.mpr hy0.ne').ne']
    ring
  rw [h]
  exact CriticalNormalize.error hl hu P

theorem before_rounding (ht : 1 ≤ t) (ht' : t ≤ 2) (hd : 4 ≤ d)
    (hm : m = order d) (hM : M = 32*m) (hP : P = precision d M) :
    |phase (r t) - estimate m M P (CriticalNegative.value P M) (B t P M)| ≤ (1/2^d)/8 := by
  obtain ⟨hr,hu,_⟩ := spec ht ht'
  have h1 : 1/2 ≤ r t := by linarith
  have h2 : r t ≤ 4 := by linarith
  obtain ⟨_,hM',_,_⟩ := count hd hm hM hP
  obtain ⟨_,hx,hxd⟩ := CriticalNegative.forward P M
  obtain ⟨hy,hyd⟩ := rounded ht ht' (d := d) (M := M) (P := P)
    (by rw [hM, hm]; rfl) hP
  have hmesh := mesh (by omega : 1 ≤ M) hP
  have hbx := (negative (by omega : 2 ≤ M) hmesh hx hxd).2.1
  have hby := (positive h1 h2 (by omega : 2 ≤ M) hmesh hy hyd).2.1
  have hlog := log_part hbx hby (hx.trans_lt (left M).2)
    ((reverse_step (by linarith : 0 < r t) M).1.trans_le hy) m P
  have hreserve := reserve h1 h2 hd hm hM hP hy hyd
  rw [abs_sub_comm] at hlog
  exact (abs_sub_le _ _ _).trans ((add_le_add le_rfl hlog).trans hreserve)

theorem final_floor (d : ℕ) (z : ℝ) : |z - roundDown d z| ≤ (1/2^d)/16 := by
  have hp : 0 < (2:ℝ)^d*16 := by positivity
  unfold roundDown
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Int.floor_le _))),
    show (1/(2:ℝ)^d)/16 = 1/(2^d*16) by ring, sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
  linarith only [Int.lt_floor_add_one (z*(2^d*16))]

theorem strong (ht : 1 ≤ t) (ht' : t ≤ 2) (hd : 4 ≤ d) :
    |phase (r t) - profile t d| ≤ 3/16*(1/2^d) := by
  have h := before_rounding ht ht' hd rfl rfl rfl
  unfold profile
  exact (abs_sub_le _ _ _).trans ((add_le_add h (final_floor d _)).trans (by linarith))

/-- Theorem 35. The center with guard bits encloses the exact critical phase. -/
theorem enclosure (ht : 1 ≤ t) (ht' : t ≤ 2) (hd : 4 ≤ d) :
    profile t d - 1/2^d ≤ phase (r t) ∧ phase (r t) ≤ profile t d + 1/2^d := by
  obtain ⟨a,b⟩ := abs_le.mp (strong ht ht' hd)
  constructor <;> linarith [show 0 < 1/(2:ℝ)^d by positivity]

#print axioms log_part
#print axioms before_rounding
#print axioms final_floor
#print axioms strong
#print axioms enclosure
end
end Periodic.CriticalProfile

