import Translation134
import Mathlib.Data.Real.Sqrt

/-!
The translated energy of Section 942. The inputs to D are signed changes
in squared deficits. A stronger induction fixes any sufficiently large LAST
squared deficit while realizing equality on all previous edges at once.
-/
open Finset Filter133.Boxes Filter134.Translation
namespace Filter134.Attain
noncomputable section
set_option maxHeartbeats 850000

def D (r x y : ℝ) :=
  if x < 0 ∨ y < 0 then max 0 (y-x) else val r (Real.sqrt x) (Real.sqrt y)

theorem nonnegative {r x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    D r x y = val r (Real.sqrt x) (Real.sqrt y) := by
  unfold D
  rw [if_neg (not_or.mpr ⟨not_lt.mpr hx, not_lt.mpr hy⟩)]

theorem support {r : ℝ} (hr : 0 < r) (hu : r < 1) (x y : ℝ) :
    (∀ t, 0 ≤ t → t ≤ 1 → price r t x y ≤ D r x y) ∧
    ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ price r t x y = D r x y := by
  unfold D
  split
  · rename_i h
    have hh : x ≤ 0 ∨ y ≤ 0 := h.imp le_of_lt le_of_lt
    constructor
    · intro t ht hw
      simpa using linear_charge hr hu ht hw le_rfl hh
    · by_cases he : y-x ≤ 0
      · exact ⟨0,le_rfl,zero_le_one,by simp [price,max_eq_left he]⟩
      · exact ⟨1,zero_le_one,le_rfl,by simp [price,den,hr.ne',max_eq_right (le_of_not_ge he)]⟩
  · rename_i h
    have hx : 0 ≤ x := le_of_not_gt (not_or.mp h).1
    have hy : 0 ≤ y := le_of_not_gt (not_or.mp h).2
    constructor
    · intro t ht hw
      simpa only [Real.sq_sqrt hx,Real.sq_sqrt hy] using
        dual_le hr hu (Real.sqrt_nonneg x) (Real.sqrt_nonneg y) ht hw
    · simpa only [Real.sq_sqrt hx,Real.sq_sqrt hy] using
        attained (b:=Real.sqrt y) hr hu (Real.sqrt_nonneg x)

theorem support_max {r : ℝ} (hr : 0 < r) (hu : r < 1) (x y : ℝ) :
    IsGreatest {v : ℝ | ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ price r t x y = v} (D r x y) := by
  refine ⟨(support hr hu x y).2,?_⟩
  rintro _ ⟨t,ht,hw,rfl⟩
  exact (support hr hu x y).1 t ht hw

theorem edge_upper {r : ℝ} (hr : 0 < r) (hu : r < 1) (a b x y : ℝ) :
    D r (a+x) (b+y) - D r a b ≤ D r x y := by
  obtain ⟨t,ht,hw,h⟩ := (support hr hu (a+x) (b+y)).2
  have ht₁ := (support hr hu a b).1 t ht hw
  have ht₂ := (support hr hu x y).1 t ht hw
  unfold price at *
  linarith

theorem homogeneous {r p : ℝ} (hr : 0 < r) (hu : r < 1) (hp : 0 ≤ p) (x y : ℝ) :
    D r (p*x) (p*y) = p*D r x y := by
  have h (t : ℝ) : price r t (p*x) (p*y) = p*price r t x y := by
    unfold price
    ring
  apply le_antisymm
  · obtain ⟨t,ht,hw,hv⟩ := (support hr hu (p*x) (p*y)).2
    rw [← hv,h]
    exact mul_le_mul_of_nonneg_left ((support hr hu x y).1 t ht hw) hp
  · obtain ⟨t,ht,hw,hv⟩ := (support hr hu x y).2
    rw [← hv,← h]
    exact (support hr hu (p*x) (p*y)).1 t ht hw

theorem down {r a b : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : b ≤ r^2*a) : D r a b = 0 := by
  have h₁ : (Real.sqrt b)^2 ≤ (r*Real.sqrt a)^2 := by
    rw [mul_pow,Real.sq_sqrt hb,Real.sq_sqrt ha]
    exact h
  have h₂ : Real.sqrt b ≤ r*Real.sqrt a := by nlinarith [mul_nonneg hr.le (Real.sqrt_nonneg a)]
  rw [nonnegative ha hb, Filter133.Boxes.val, if_pos h₂]

theorem up {r a b : ℝ} (hr : 0 < r) (hu : r < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a < r^2*b) : D r a b = b-a := by
  have h₁ : (Real.sqrt a)^2 < (r*Real.sqrt b)^2 := by
    rw [mul_pow,Real.sq_sqrt hb,Real.sq_sqrt ha]
    exact h
  have h₂ : Real.sqrt a < r*Real.sqrt b := by nlinarith [mul_nonneg hr.le (Real.sqrt_nonneg b)]
  have h₃ := mul_le_of_le_one_left (Real.sqrt_nonneg a) hu.le
  have h₄ := mul_le_of_le_one_left (Real.sqrt_nonneg b) hu.le
  rw [nonnegative ha hb,Filter133.Boxes.val,if_neg (by linarith : ¬ Real.sqrt b ≤ r*Real.sqrt a),
    if_pos h₂,Real.sq_sqrt hb,Real.sq_sqrt ha]

theorem outside {r x y : ℝ} (hr : 0 < r) (hu : r < 1) (h : x ≤ 0 ∨ y ≤ 0) :
    D r x y = max 0 (y-x) := by
  apply le_antisymm
  · obtain ⟨t,ht,hw,hv⟩ := (support hr hu x y).2
    rw [← hv]
    simpa using linear_charge hr hu ht hw le_rfl h
  · apply max_le
    · simpa [price] using (support hr hu x y).1 0 le_rfl zero_le_one
    · simpa [price,den,hr.ne'] using (support hr hu x y).1 1 zero_le_one le_rfl

def joinable (r x y L : ℝ) : Prop :=
  ∃ H : ℝ, ∀ b : ℝ, H ≤ b → 0 ≤ b ∧ 0 ≤ b+y ∧
    ∃ a : ℝ, L ≤ a ∧ D r (a+x) (b+y) - D r a b = D r x y

-- The previous endpoint can be taken arbitrarily large in the zero-price region.
theorem join_down {r x y : ℝ} (hr : 0 < r) (hz : D r x y = 0) (L : ℝ) :
    joinable r x y L := by
  have hp : 0 < r^2 := by positivity
  refine ⟨max 0 (-y), ?_⟩
  intro b hb
  have h₁ : 0 ≤ b := (max_le_iff.mp hb).1
  have h₂ : 0 ≤ b+y := by linarith [(max_le_iff.mp hb).2]
  let a := max L (max (b/r^2) ((b+y)/r^2-x))
  have h₃ : max (b/r^2) ((b+y)/r^2-x) ≤ a := le_max_right _ _
  have h₄ : b/r^2 ≤ a := (max_le_iff.mp h₃).1
  have h₅ : (b+y)/r^2 ≤ a+x := sub_le_iff_le_add.mp (max_le_iff.mp h₃).2
  have h₆ := (div_nonneg h₁ hp.le).trans h₄
  have h₇ := (div_nonneg h₂ hp.le).trans h₅
  refine ⟨h₁,h₂,a,le_max_left _ _,?_⟩
  rw [down hr h₇ h₂ ((div_le_iff₀' hp).mp h₅),down hr h₆ h₁ ((div_le_iff₀' hp).mp h₄),
    hz,sub_zero]

-- In the unit-price region use a fixed allowed predecessor and a large output.
theorem join_up {r x y : ℝ} (hr : 0 < r) (hu : r < 1)
    (hz : D r x y = y-x) (L : ℝ) : joinable r x y L := by
  let a := max L (max 0 (-x))
  have ha : max 0 (-x) ≤ a := le_max_right _ _
  have h₁ : 0 ≤ a := (max_le_iff.mp ha).1
  have h₂ : 0 ≤ a+x := by linarith [(max_le_iff.mp ha).2]
  have hp : 0 < r^2 := by positivity
  refine ⟨max (a/r^2) ((a+x)/r^2-y)+1, ?_⟩
  intro b hb
  have hh : max (a/r^2) ((a+x)/r^2-y) < b := by linarith
  have h₃ : a/r^2 < b := (max_lt_iff.mp hh).1
  have h₄ : (a+x)/r^2 < b+y := sub_lt_iff_lt_add.mp (max_lt_iff.mp hh).2
  have h₅ := (div_nonneg h₁ hp.le).trans h₃.le
  have h₆ := (div_nonneg h₂ hp.le).trans h₄.le
  refine ⟨h₅,h₆,a,le_max_left _ _,?_⟩
  rw [up hr hu h₂ h₆ ((div_lt_iff₀' hp).mp h₄),up hr hu h₁ h₅ ((div_lt_iff₀' hp).mp h₃),hz]
  ring

-- If both errors are positive, keep both successive pairs on the same ray.
theorem join_ray {r x y : ℝ} (hr : 0 < r) (hu : r < 1)
    (hx : 0 < x) (hy : 0 < y) (L : ℝ) : joinable r x y L := by
  refine ⟨max 0 (L/x)*y, ?_⟩
  intro b hb
  have hp : max 0 (L/x) ≤ b/y := (le_div_iff₀ hy).mpr hb
  have h₀ : 0 ≤ b/y := (max_le_iff.mp hp).1
  have h₁ : 0 ≤ b := (mul_nonneg (le_max_left _ _) hy.le).trans hb
  have h₂ : L ≤ b/y*x := (div_le_iff₀ hx).mp (max_le_iff.mp hp).2
  have h₃ : b/y*y = b := div_mul_cancel₀ _ hy.ne'
  have h₄ : (b/y+1)*x = b/y*x+x := by ring
  have h₅ : (b/y+1)*y = b+y := by rw [add_mul,one_mul,h₃]
  have h₆ := homogeneous hr hu h₀ x y
  have h₇ := homogeneous hr hu (show 0 ≤ b/y+1 by linarith) x y
  rw [h₃] at h₆
  rw [h₄,h₅] at h₇
  exact ⟨h₁,by linarith,b/y*x,h₂,by rw [h₆,h₇]; ring⟩

theorem join_edge {r : ℝ} (hr : 0 < r) (hu : r < 1) (x y L : ℝ) :
    joinable r x y L := by
  by_cases h : x ≤ 0 ∨ y ≤ 0
  · have hh := outside hr hu h
    rcases le_total (y-x) 0 with he|he
    · exact join_down hr (hh.trans (max_eq_left he)) L
    · exact join_up hr hu (hh.trans (max_eq_right he)) L
  · exact join_ray hr hu (lt_of_not_ge (not_or.mp h).1) (lt_of_not_ge (not_or.mp h).2) L

def allowed (u e : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i ≤ n, 0 ≤ u i ∧ 0 ≤ u i + e i

def equality (r u e : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i < n, D (r i) (u i + e i) (u (i+1) + e (i+1)) - D (r i) (u i) (u (i+1)) =
    D (r i) (e i) (e (i+1))

theorem simultaneous (r e : ℕ → ℝ) (n : ℕ)
    (hr : ∀ i < n, 0 < r i) (hu : ∀ i < n, r i < 1) :
    ∃ H : ℝ, ∀ b : ℝ, H ≤ b → ∃ u : ℕ → ℝ,
      u n = b ∧ allowed u e n ∧ equality r u e n := by
  induction n with
  | zero =>
    refine ⟨max 0 (-e 0),?_⟩
    intro b hb
    refine ⟨fun _ => b,rfl,?_,by intro i hi; omega⟩
    intro i hi
    rw [show i = 0 by omega]
    exact ⟨(max_le_iff.mp hb).1,by linarith [(max_le_iff.mp hb).2]⟩
  | succ n ih =>
    obtain ⟨L,hL⟩ := ih (fun i h => hr i (by omega)) (fun i h => hu i (by omega))
    obtain ⟨H,hH⟩ := join_edge (hr n n.lt_succ_self) (hu n n.lt_succ_self) (e n) (e (n+1)) L
    refine ⟨H,?_⟩
    intro b hb
    obtain ⟨hb₀,hb₁,a,ha,hstep⟩ := hH b hb
    obtain ⟨u,hend,hok,hpath⟩ := hL a ha
    let v : ℕ → ℝ := fun i => if i ≤ n then u i else b
    have hv : ∀ i ≤ n, v i = u i := fun i hi => if_pos hi
    have hv' : v (n+1) = b := if_neg (by omega)
    refine ⟨v,hv',?_,?_⟩
    · intro i hi
      by_cases h : i ≤ n
      · rw [hv i h]
        exact hok i h
      · rw [show i = n+1 by omega,hv']
        exact ⟨hb₀,hb₁⟩
    · intro i hi
      by_cases h : i < n
      · rw [hv i h.le,hv (i+1) h]
        exact hpath i h
      · rw [show i = n by omega,hv n le_rfl,hend,hv']
        exact hstep

def F (r u : ℕ → ℝ) (n : ℕ) := path r (fun i => Real.sqrt (u i)) n
def bill (r e : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, D (r i) (e i) (e (i+1))

theorem read_difference (r u e : ℕ → ℝ) (n : ℕ) (h : allowed u e n) :
    F r (u+e) n - F r u n =
    ∑ i ∈ range n, (D (r i) (u i + e i) (u (i+1) + e (i+1)) - D (r i) (u i) (u (i+1))) := by
  unfold F path
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [nonnegative (h i hi'.le).2 (h (i+1) hi').2,nonnegative (h i hi'.le).1 (h (i+1) hi').1]
  rfl

-- The objective is the actual debit from Boxes133 on both nonnegative
-- squared-deficit paths. The error vector e has no sign restriction.
theorem exact_translation (r e : ℕ → ℝ) (n : ℕ)
    (hr : ∀ i < n, 0 < r i) (hu : ∀ i < n, r i < 1) :
    IsGreatest {v : ℝ | ∃ u : ℕ → ℝ, allowed u e n ∧ F r (u+e) n - F r u n = v}
      (bill r e n) := by
  constructor
  · obtain ⟨H,hH⟩ := simultaneous r e n hr hu
    obtain ⟨u,_,hok,hpath⟩ := hH H le_rfl
    refine ⟨u,hok,?_⟩
    rw [read_difference r u e n hok]
    exact sum_congr rfl fun i hi => hpath i (mem_range.mp hi)
  · rintro _ ⟨u,hok,rfl⟩
    rw [read_difference r u e n hok]
    exact sum_le_sum fun i hi => edge_upper (hr i (mem_range.mp hi))
      (hu i (mem_range.mp hi)) (u i) (u (i+1)) (e i) (e (i+1))

theorem upper_bill (r e : ℕ → ℝ) (n : ℕ) (E : ℝ)
    (hr : ∀ i < n, 0 < r i) (hu : ∀ i < n, r i < 1) (hE : 0 ≤ E)
    (he : ∀ i < n, min (e i) (e (i+1)) ≤ E) :
    bill r e n ≤ variation e n + E*mass r n := by
  unfold bill variation mass
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  obtain ⟨t,ht,hw,hv⟩ := (support (hr i h) (hu i h) (e i) (e (i+1))).2
  rw [← hv,mul_comm E]
  exact linear_charge (hr i h) (hu i h) ht hw hE (min_le_iff.mp (he i h))

theorem constant_bill (r : ℕ → ℝ) (n : ℕ) (E : ℝ)
    (hr : ∀ i < n, 0 < r i) (hu : ∀ i < n, r i < 1) (hE : 0 ≤ E) :
    bill r (fun _ => E) n = variation (fun _ => E) n + E*mass r n := by
  unfold bill variation mass
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [nonnegative hE hE,diagonal (hr i h) (hu i h) (Real.sqrt_nonneg E),Real.sq_sqrt hE]
  simp [mul_comm]

#print axioms nonnegative
#print axioms support
#print axioms support_max
#print axioms edge_upper
#print axioms homogeneous
#print axioms down
#print axioms up
#print axioms outside
#print axioms join_down
#print axioms join_up
#print axioms join_ray
#print axioms join_edge
#print axioms simultaneous
#print axioms read_difference
#print axioms exact_translation
#print axioms upper_bill
#print axioms constant_bill
end
end Filter134.Attain
