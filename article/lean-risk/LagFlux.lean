import PoleGram
namespace Periodic.LagFlux
noncomputable section
set_option maxHeartbeats 1800000

def cost (W r u U b : ℝ) := W*|r| + u*max b 0 + (U-u)*max (-b) 0

theorem slack {v r u U d b β W : ℝ} (hv : |v| ≤ W)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (hd' : d ≤ U)
    (hb : 0 ≤ β) (hc : d*β = 0) :
    v*r + (u-d)*(b-β) ≤ cost W r u U b := by
  have hx := le_trans (le_abs_self (v*r)) (show |v*r| ≤ W*|r| by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _))
  unfold cost
  rcases le_total 0 b with h|h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    nlinarith only [hx,hc,mul_nonneg hd h,mul_nonneg hu hb]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    nlinarith only [hx,hc,mul_le_mul_of_nonpos_right hd' h,mul_nonneg hu hb]

/-- Index n corresponds to n+1 cells and n interior residuals.
    A and B are differences of signed moments, b and β the two tap lists. -/
structure Data (n : ℕ) where
  v : ℕ → ℝ
  u : ℕ → ℝ
  d : ℕ → ℝ
  W : ℕ → ℝ
  r : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  b : ℕ → ℝ
  β : ℕ → ℝ
  E : ℕ → ℝ
  U : ℝ
  init : v 0 = 0 ∧ u 0 = 0 ∧ d 0 = 0 ∧ E 0 = 0
  bound : ∀ j ≤ n+1, |v j| ≤ W j
  depth : ∀ j ≤ n, 0 ≤ u j ∧ u j ≤ U ∧ 0 ≤ d j ∧ d j ≤ U
  comp : ∀ j ≤ n, 0 ≤ β j ∧ d j * β j = 0
  energy : ∀ j ≤ n, E (j+1) = E j + v j*A j + v (j+1)*B j
  mono : ∀ i j, i ≤ j → j ≤ n+1 → E i ≤ E j
  balance : ∀ j < n, B j + A (j+1) = r (j+1) -
    ((u j-d j)-2*(u (j+1)-d (j+1))+(u (j+2)-d (j+2)))
  taps : ∀ j < n, b (j+1)-β (j+1) = 2*v (j+1)-v j-v (j+2)

variable {n : ℕ} (g : Data n)

def budget (m : ℕ) := ∑ j ∈ Finset.range m,
    cost (g.W (j+1)) (g.r (j+1)) (g.u (j+1)) g.U (g.b (j+1))

def flux (m : ℕ) := g.E (m+1) - g.v (m+1)*g.B m -
    ((g.u m-g.d m)*g.v (m+1)-g.v m*(g.u (m+1)-g.d (m+1)))

theorem step (j : ℕ) (h : j < n) :
    flux g (j+1) - flux g j = g.v (j+1)*g.r (j+1) +
      (g.u (j+1)-g.d (j+1))*(g.b (j+1)-g.β (j+1)) := by
  unfold flux
  rw [g.energy (j+1) h,g.taps j h]
  nlinarith only [congrArg (fun t : ℝ => g.v (j+1) * t) (g.balance j h)]

theorem sum (m : ℕ) (h : m ≤ n) : flux g m ≤ budget g m := by
  induction m with
  | zero =>
    obtain ⟨a,b,c,d⟩ := g.init
    simp [flux,budget,g.energy 0 h,a,b,c,d]
  | succ j ih =>
    have ht := g.depth (j+1) h
    have s := slack (b:=g.b (j+1)) (r:=g.r (j+1)) (g.bound (j+1) (by omega))
      ht.1 ht.2.2.1 ht.2.2.2 (g.comp (j+1) h).1 (g.comp (j+1) h).2
    change flux g (j+1) ≤ budget g (j+1)
    have k := ih (by omega)
    unfold budget at k ⊢
    rw [Finset.sum_range_succ]
    linarith only [s,k,step g j h]

theorem budget_mono (m : ℕ) (h : m ≤ n) : budget g m ≤ budget g n := by
  unfold budget
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro j hj _
  have hh := Finset.mem_range.mp hj
  have a := g.depth (j+1) hh
  have b : 0 ≤ g.W (j+1) := le_trans (abs_nonneg _) (g.bound _ (by omega))
  unfold cost
  exact add_nonneg (add_nonneg (mul_nonneg b (abs_nonneg _))
    (mul_nonneg a.1 (le_max_right _ _))) (mul_nonneg (sub_nonneg.mpr a.2.1) (le_max_right _ _))

theorem cut (m : ℕ) (h : m ≤ n) (hm : g.u m = g.d m)
    (hs : g.u (m+1) = g.d (m+1)) :
    g.E m ≤ budget g n - g.v m * g.A m := by
  have e := (sum g m h).trans (budget_mono g m h)
  unfold flux at e
  rw [g.energy m h,hm,hs] at e
  linarith

theorem first (h : g.u n = g.d n) (hs : g.u (n+1) = g.d (n+1)) (hb : |g.B n| ≤ 1) :
    g.E (n+1) ≤ budget g n + g.W (n+1) := by
  have e := sum g n le_rfl
  unfold flux at e
  rw [h,hs] at e
  have u : g.v (n+1) * g.B n ≤ g.W (n+1)*1 := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul (g.bound _ le_rfl) hb (abs_nonneg _)
      ((abs_nonneg _).trans (g.bound _ le_rfl))
  linarith

#print axioms slack
#print axioms step
#print axioms sum
#print axioms budget_mono
#print axioms cut
#print axioms first
end
end Periodic.LagFlux
