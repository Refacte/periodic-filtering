import Corridor

/-! A sharp endpoint for a signed recurrence under all interval constraints.
In this file t = width r i is the horizontal length of edge i, from i to i+1.
The data r i, b i, q i and η i all act on that edge. -/

open Finset Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1800000

def total (b : Path) : Path := fun j => ∑ i ∈ range j, b i
def gainAt (r : Path) : Path := fun j => ∏ i ∈ range j, r i
def width (r : Path) : Path := inc fun i => 1 / (gainAt r i)^2
def debit (r η : Path) : Path := fun i => (max (-(η i)) 0)^2 / (1-(r i)^2)

def state (r q η : Path) (z : ℝ) : Path
  | 0 => z
  | i+1 => r i * state r q η z i + q i + η i

def Admissible (r b : Path) (B : ℝ) (n : ℕ) (η : Path) : Prop :=
  ∀ u v : ℕ, u < v → v ≤ n →
    ∑ i ∈ Ico u v, debit r η i ≤ B + ∑ i ∈ Ico u v, b i

def active (Y r : Path) (m : ℕ) : Path := fun i =>
  if i < m then -Real.sqrt ((1-(r i)^2) * inc Y i) else 0

def endpoint (r q : Path) (z : ℝ) (m : ℕ) (Y : Path) :=
  state r q 0 z m - gainAt r m * ∑ i ∈ range m, Real.sqrt (width r i * inc Y i)

theorem inc_total (b : Path) (i : ℕ) : inc (total b) i = b i := by
  simp [inc,total,sum_range_succ]

theorem monotone_total {b : Path} {n : ℕ}
    (hb : ∀ i < n, 0 ≤ b i) {u v : ℕ} (hu : u ≤ v) (hv : v ≤ n) :
    total b u ≤ total b v := by
  rw [← sub_nonneg]
  unfold total
  rw [← sum_Ico_eq_sub b hu]
  exact sum_nonneg (fun i hi => hb i ((mem_Ico.mp hi).2.trans_le hv))

theorem all_intervals {r b η : Path} {B : ℝ} {n : ℕ} (hB : 0 ≤ B) :
    Admissible r b B n η ↔ intervals (total (debit r η)) (total b) B n := by
  constructor
  · intro a u v huv hv
    rcases huv.eq_or_lt with e|l
    · subst v; linarith
    have h := a u v l hv
    rw [sum_Ico_eq_sub _ l.le,sum_Ico_eq_sub _ l.le] at h
    unfold total
    linarith
  · intro h u v l hv
    have a := h u v l.le hv
    unfold total at a
    rw [sum_Ico_eq_sub _ l.le,sum_Ico_eq_sub _ l.le]
    linarith

theorem gainAt_pos {r : Path} {m : ℕ} (hr : ∀ i < m, 0 < r i ∧ r i < 1)
    {j : ℕ} (hj : j ≤ m) : 0 < gainAt r j :=
  prod_pos fun _ hi => (hr _ ((mem_range.mp hi).trans_le hj)).1

theorem span_pos {x : ℝ} (h : 0 < x ∧ x < 1) : 0 < 1-x^2 := by
  nlinarith [h.1,h.2]

theorem width_eq {r : Path} {m : ℕ} (hr : ∀ i < m, 0 < r i ∧ r i < 1)
    {i : ℕ} (hi : i < m) : width r i = (1-(r i)^2)/(gainAt r (i+1))^2 := by
  have hx := gainAt_pos hr hi.le
  have hy := (hr i hi).1
  have e : gainAt r (i+1) = gainAt r i*r i := prod_range_succ _ _
  change 1/(gainAt r (i+1))^2 - 1/(gainAt r i)^2 = _
  rw [e]
  field_simp

theorem width_pos {r : Path} {m : ℕ} (hr : ∀ i < m, 0 < r i ∧ r i < 1) :
    ∀ i < m, 0 < width r i := by
  intro i hi
  rw [width_eq hr hi]
  exact div_pos (span_pos (hr _ hi)) (sq_pos_of_pos (gainAt_pos hr (Nat.succ_le_of_lt hi)))

theorem path_value {T Y : Path} {m : ℕ} (ht : ∀ i < m, 0 < T i) :
    val T Y m 0 = ∑ i ∈ range m, Real.sqrt (T i * inc Y i) := by
  apply sum_congr rfl
  intro i hi
  have h := ht i (mem_range.mp hi)
  calc
    _ = Real.sqrt ((T i)^2) * Real.sqrt (inc Y i / T i) := by
      rw [Real.sqrt_sq h.le,add_zero]
    _ = _ := by
      rw [← Real.sqrt_mul (sq_nonneg _)]
      congr 1
      field_simp

theorem slot {r η : Path} {m : ℕ} (hr : ∀ i < m, 0 < r i ∧ r i < 1)
    {i : ℕ} (hi : i < m) :
    Real.sqrt (width r i * debit r η i) = max (-(η i)) 0 / gainAt r (i+1) := by
  have hx := gainAt_pos hr (Nat.succ_le_of_lt hi)
  have hy := span_pos (hr _ hi)
  have eq : width r i * debit r η i = (max (-(η i)) 0 / gainAt r (i+1))^2 := by
    rw [width_eq hr hi]
    unfold debit
    field_simp
  rw [eq,Real.sqrt_sq (div_nonneg (le_max_right _ _) hx.le)]

theorem unroll (q η : Path) (z : ℝ) {r : Path} {m : ℕ}
    (hr : ∀ i < m, 0 < r i ∧ r i < 1) :
    state r q η z m = state r q 0 z m +
      gainAt r m * ∑ i ∈ range m, η i / gainAt r (i+1) := by
  induction m with
  | zero => simp [state]
  | succ m ih =>
    have h := gainAt_pos hr le_rfl
    have cancel := mul_div_cancel₀ (η m) h.ne'
    rw [state,state,ih (fun i hi => hr i (by omega)),sum_range_succ,mul_add (gainAt r (m+1)),cancel]
    rw [show gainAt r (m+1) = gainAt r m*r m from prod_range_succ _ _]
    simp only [Pi.zero_apply]
    ring

theorem endpoint_le (q : Path) (z : ℝ)
    {r b η Y : Path} {B : ℝ} {m n : ℕ} (hm : m ≤ n)
    (hr : ∀ i < m, 0 < r i ∧ r i < 1) (hB : 0 ≤ B)
    (p : Polygon (width r) (total b) B m Y)
    (a : Admissible r b B n η) :
    endpoint r q z m Y ≤ state r q η z m := by
  have hI := (all_intervals hB).mp a
  have sub : intervals (total (debit r η)) (total b) B m :=
    fun u v huv hv => hI u v huv (hv.trans hm)
  have hcost : ∀ i < m, 0 ≤ inc (total (debit r η)) i := by
    intro i hi
    rw [inc_total]
    exact div_nonneg (sq_nonneg _) (span_pos (hr _ hi)).le
  have h := optimal (width_pos hr) p.bends hcost p.forward sub p.start p.finish
  rw [path_value (width_pos hr),path_value (width_pos hr)] at h
  unfold endpoint
  rw [unroll q η z hr,sub_eq_add_neg,← mul_neg]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (gainAt_pos hr le_rfl).le
  apply le_trans (neg_le_neg h)
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro i hi
  have v := mem_range.mp hi
  rw [inc_total,slot hr v,← neg_div]
  apply div_le_div_of_nonneg_right _ (gainAt_pos hr (Nat.succ_le_of_lt v)).le
  exact neg_le.mp (le_max_left _ _)

theorem active_cost {r Y : Path} {m : ℕ}
    (hr : ∀ i < m, 0 < r i ∧ r i < 1) (hy : ∀ i < m, 0 ≤ inc Y i)
    (i : ℕ) : debit r (active Y r m) i = if i < m then inc Y i else 0 := by
  unfold debit active
  by_cases h : i < m
  · have v := span_pos (hr i h)
    rw [if_pos h,if_pos h,neg_neg,max_eq_left (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg v.le (hy i h)),mul_div_cancel_left₀ _ v.ne']
  · simp [h]

theorem active_total {r Y : Path} {m : ℕ}
    (hr : ∀ i < m, 0 < r i ∧ r i < 1) (hy : ∀ i < m, 0 ≤ inc Y i)
    (i : ℕ) : total (debit r (active Y r m)) i = Y (min i m) - Y 0 := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    have step := inc_total (debit r (active Y r m)) i
    rw [inc, ih, active_cost hr hy] at step
    by_cases h : i < m
    · rw [if_pos h,min_eq_left h.le,inc] at step
      rw [min_eq_left (Nat.succ_le_of_lt h)]
      linarith
    · have v := le_of_not_gt h
      rw [if_neg h,min_eq_right v] at step
      rw [min_eq_right (by omega : m ≤ i+1)]
      linarith

theorem feasible {r b Y : Path} {B : ℝ} {m n : ℕ} (hB : 0 ≤ B)
    (hr : ∀ i < m, 0 < r i ∧ r i < 1) (hb : ∀ i < n, 0 ≤ b i)
    (p : Polygon (width r) (total b) B m Y) :
    Admissible r b B n (active Y r m) := by
  apply (all_intervals hB).mpr
  intro u v hu hv
  rw [active_total hr p.forward,active_total hr p.forward]
  by_cases h : u ≤ m
  · rw [min_eq_left h]
    have t := monotone_total hb (min_le_left v m) hv
    linarith only [t,p.lower u h,p.upper (min v m) (min_le_right _ _)]
  · rw [min_eq_right (by omega : m ≤ u),min_eq_right (by omega : m ≤ v)]
    linarith only [hB,monotone_total hb hu hv]

theorem exact_value (q : Path) (z : ℝ) {r Y : Path} {m : ℕ}
    (hr : ∀ i < m, 0 < r i ∧ r i < 1) (hy : ∀ i < m, 0 ≤ inc Y i) :
    state r q (active Y r m) z m = endpoint r q z m Y := by
  unfold endpoint
  rw [unroll _ _ _ hr,sub_eq_add_neg,← mul_neg,← sum_neg_distrib]
  congr 2
  apply sum_congr rfl
  intro i hi
  have v := mem_range.mp hi
  have t := slot (η := active Y r m) hr v
  rw [active_cost hr hy,if_pos v] at t
  rw [t,← neg_div]
  unfold active
  rw [if_pos v,neg_neg,max_eq_left (Real.sqrt_nonneg _)]

/-- Theorem 377. The contact polygon is unique on vertices 0 through m.
Its explicit signed path attains the minimum over paths admissible to n. -/
theorem two_walls (r b q : Path) (B z : ℝ) (n m : ℕ)
    (hm : 0 < m) (hmn : m ≤ n)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1)
    (hb : ∀ i < n, 0 ≤ b i) (hB : 0 ≤ B) :
    ∃ Y, Polygon (width r) (total b) B m Y ∧
      (∀ X, Polygon (width r) (total b) B m X → ∀ j ≤ m, X j = Y j) ∧
      Admissible r b B n (active Y r m) ∧
      state r q (active Y r m) z m = endpoint r q z m Y ∧
      (∀ η, Admissible r b B n η → endpoint r q z m Y ≤ state r q η z m) := by
  have g : ∀ i < m, 0 < r i ∧ r i < 1 := fun i h => hr i (h.trans_le hmn)
  have incs : ∀ i < m, total b i ≤ total b (i+1) := fun i h =>
    monotone_total hb i.le_succ (h.trans_le hmn)
  obtain ⟨Y,w⟩ := existence hm hB (width_pos g) incs
  exact ⟨Y,w,fun _ x => unique (width_pos g) x w,feasible hB g hb w,
    exact_value q z g w.forward,fun _ h => endpoint_le q z hmn g hB w h⟩

#print axioms inc_total
#print axioms monotone_total
#print axioms all_intervals
#print axioms gainAt_pos
#print axioms span_pos
#print axioms width_eq
#print axioms width_pos
#print axioms path_value
#print axioms slot
#print axioms unroll
#print axioms endpoint_le
#print axioms active_cost
#print axioms active_total
#print axioms feasible
#print axioms exact_value
#print axioms two_walls
end
end Periodic.Corridor
