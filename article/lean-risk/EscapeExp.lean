import EscapeHorner
namespace Periodic.EscapeExp
noncomputable section
open Real Periodic.EscapeSeries Periodic.EscapeHorner
set_option maxHeartbeats 1000000
variable {a x d : ℝ} {D K : ℕ}

def mesh (D : ℕ) : ℝ := 1/2^D

def initial (a : ℝ) (D : ℕ) : ℤ := ⌈a * 2^D⌉

def argument (a : ℝ) (D : ℕ) : ℝ := (initial a D:ℝ)/2^D

def degree (a : ℝ) (D : ℕ) : ℕ := max D (8*⌈argument a D⌉₊)

def numerator (a : ℝ) (D : ℕ) : ℤ :=
  roll (2^D) (initial a D) (degree a D) (2^D) + 1

def result (a : ℝ) (D : ℕ) : ℝ := (numerator a D:ℝ)/2^D

theorem mesh_bounds (D : ℕ) : 0 < mesh D ∧ mesh D ≤ 1 := by
  unfold mesh
  exact ⟨by positivity, one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num)) |>.trans
    (by norm_num)⟩

theorem shift (a : ℝ) (D : ℕ) : a ≤ argument a D ∧ argument a D < a + mesh D := by
  unfold mesh argument initial
  rw [le_div_iff₀ (by positivity : (0:ℝ) < 2^D), div_lt_iff₀ (by positivity : (0:ℝ) < 2^D),
    add_mul, div_mul_cancel₀ _ (by positivity : (2:ℝ)^D ≠ 0)]
  exact ⟨Int.le_ceil _, Int.ceil_lt_add_one _⟩

theorem degrees (a : ℝ) (D : ℕ) :
    D ≤ degree a D ∧ 8*argument a D ≤ (degree a D:ℝ) := by
  refine ⟨le_max_left _ _,?_⟩
  have h : 8*⌈argument a D⌉₊ ≤ degree a D := le_max_right _ _
  have he : (8:ℝ)*⌈argument a D⌉₊ ≤ (degree a D:ℝ) := by exact_mod_cast h
  linarith [Nat.le_ceil (argument a D)]

theorem raw {A : ℤ} (hx : 0 ≤ x) (hA : (A:ℝ)/2^D = x) (h : 8*x ≤ K) (hd : D ≤ K) :
    exp x ≤ ((roll (2^D) A K (2^D)+1 : ℤ):ℝ)/2^D ∧
    ((roll (2^D) A K (2^D)+1 : ℤ):ℝ)/2^D ≤ (1+2*mesh D)*exp x := by
  have hH : (0:ℤ) < 2^D := by positivity
  obtain ⟨hu,hv⟩ := summed (A := A) hH hx (by push_cast; exact hA) K
  have ht := truncation hx h hd
  push_cast at hu hv ⊢
  unfold mesh
  rw [add_div]
  constructor
  · linarith [show (0:ℝ) ≤ 1/2^D by positivity]
  · linarith [mul_le_mul_of_nonneg_left (one_le_exp hx) (by positivity : (0:ℝ) ≤ 1/2^D)]

theorem shift_factor (hx : x ≤ a+d) (hd : 0 ≤ d) (hh : d ≤ 1) :
    (1+2*d)*exp x ≤ (1+8*d)*exp a := by
  have hu := abs_exp_sub_one_le (by rwa [abs_of_nonneg hd] : |d| ≤ 1)
  rw [abs_of_nonneg hd] at hu
  have hb : exp d ≤ 1+2*d := by linarith [(abs_le.mp hu).2]
  have hc : (1+2*d)*(1+2*d) ≤ 1+8*d := by nlinarith
  have he := exp_le_exp.mpr hx
  rw [exp_add, mul_comm (exp a)] at he
  calc
    _ ≤ (1+2*d)*((1+2*d)*exp a) := mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (exp_pos _).le

/-- Upward exponential enclosure, valid for every nonnegative real input. -/
theorem enclosure (ha : 0 ≤ a) (D : ℕ) :
    exp a ≤ result a D ∧ result a D ≤ (1+8*mesh D)*exp a := by
  obtain ⟨h,h'⟩ := shift a D
  obtain ⟨hh,hk⟩ := degrees a D
  obtain ⟨hd,he⟩ := mesh_bounds D
  obtain ⟨l,u⟩ := raw (A := initial a D) (ha.trans h) rfl hk hh
  exact ⟨(exp_le_exp.mpr h).trans l, u.trans (shift_factor h'.le hd.le he)⟩

#print axioms mesh_bounds
#print axioms shift
#print axioms degrees
#print axioms raw
#print axioms shift_factor
#print axioms enclosure
end
end Periodic.EscapeExp
