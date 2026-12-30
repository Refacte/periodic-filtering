import EscapeScale
import EscapeRound
namespace Periodic.EscapeJump
open EscapeOrbit EscapeMajor EscapeRound EscapeTable EscapeNewton EscapeScale
noncomputable section
set_option maxHeartbeats 1000000
variable {M X V : ℤ} {x v : ℝ} {i j k R m : ℕ} {g : ℕ → ℤ}

/-- The quotient is Euclidean division by a positive integer, including
    for negative extrapolated numerators. -/
def units (M : ℤ) (m j : ℕ) (g : ℕ → ℤ) : ℤ :=
  extrapolate m j g / (2*M)^m

def output (M : ℤ) (m j : ℕ) (g : ℕ → ℤ) : ℝ :=
  ((M + units M m j g - 1 : ℤ) : ℝ) / M

theorem quotient (hM : 0 < M) (hX : (X:ℝ) = M*x) (hV : (V:ℝ) = M*v)
    (hg : ∀ t ≤ m, g t = numerator X V M m t) (j : ℕ) :
    units M m j g = ⌊cut (orbit v x j) m / (1/(M:ℝ))⌋ := by
  let y := cut (orbit v x j) m / (1/(M:ℝ))
  have he : y * (((2*M)^m : ℤ) : ℝ) = ((extrapolate m j g : ℤ) : ℝ) := by
    rw [exact_numerator hX hV hg]
    unfold y
    push_cast
    rw [one_div, div_inv_eq_mul]
    ring
  have hu := Int.mul_cast_floor_div_cancel_of_pos (by positivity : (0:ℤ) < (2*M)^m) y
  rw [he, Int.floor_intCast] at hu
  exact hu

theorem exact_output (hM : 0 < M) (hX : (X:ℝ) = M*x) (hV : (V:ℝ) = M*v)
    (hg : ∀ t ≤ m, g t = numerator X V M m t) (j : ℕ) :
    output M m j g = jump (1/(M:ℝ)) v x j m := by
  unfold output jump floorGrid
  rw [quotient hM hX hV hg]
  push_cast
  field_simp

/-- Correctness of the signed integer jump at the target time, using
    just the numerator table at times 0 through depth R k. -/
theorem block (hM : 0 < M) (hX : (X:ℝ) = M*x) (hV : (V:ℝ) = M*v)
    (hg : ∀ t ≤ depth R k, g t = numerator X V M (depth R k) t)
    (hv : 0 ≤ v) (hv' : v ≤ (R*(1/(M:ℝ)))^2) (hx : |x| ≤ R*(1/(M:ℝ)))
    (hk : 0 < k) (h : 4*2^k*(R*(1/(M:ℝ)))*j ≤ 1) :
    (f v)^[j] (x+1)-3*(1/(M:ℝ)) ≤ output M (depth R k) j g ∧
    output M (depth R k) j g ≤ (f v)^[j] (x+1) := by
  rw [exact_output hM hX hV hg]
  exact EscapeRound.block (by positivity) hv hv' hx hk h

theorem shadow (hM : 0 < M) (hX : (X:ℝ) = M*x) (hV : (V:ℝ) = M*v)
    (hg : ∀ t ≤ depth R k, g t = numerator X V M (depth R k) t)
    (hv : 6*(1/(M:ℝ)) ≤ v) (hv' : v ≤ (R*(1/(M:ℝ)))^2) (hx : |x| ≤ R*(1/(M:ℝ)))
    (hk : 0 < k) (h : 4*2^k*(R*(1/(M:ℝ)))*(↑(j+1 : ℕ)) ≤ 1)
    (ha : yval (v-6*(1/(M:ℝ))) i ≤ x+1) (hb : x+1 ≤ yval v i) :
    yval (v-6*(1/(M:ℝ))) (i+j+1) ≤ output M (depth R k) (j+1) g ∧
    output M (depth R k) (j+1) g ≤ yval v (i+j+1) := by
  rw [exact_output hM hX hV hg]
  exact EscapeRound.shadow (by positivity) hv hv' hx hk h ha hb

#print axioms quotient
#print axioms exact_output
#print axioms block
#print axioms shadow
end
end Periodic.EscapeJump

