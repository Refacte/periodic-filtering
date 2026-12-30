import Endpoint

/-! Exact coherent forecasts (§1001) and conditional parity-specific bounds.
Only the two endpoint observation errors enter the comparison. -/

namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1800000

def deltaOf (r g : Path) : Path := fun j =>
  (g (j+1) - 1) - r j * (g j - 1)

def forecast (r g : Path) : Path := state r (deltaOf r g) 0 5.7809

theorem closed_form (r g : Path) (m : ℕ) :
    1 + forecast r g m = g m - gainAt r m * (g 0 - 6.7809) := by
  unfold forecast
  induction m with
  | zero => simp [state,gainAt]; ring
  | succ m ih =>
    rw [state,show gainAt r (m+1) = gainAt r m * r m from Finset.prod_range_succ _ _]
    simp only [deltaOf,Pi.zero_apply] at *
    linarith only [congrArg (fun x => r m * x) ih]

theorem interval_trigger {r g : Path} {m : ℕ} {C D : ℝ}
    (hp : 0 ≤ gainAt r m) (hc : C ≤ g m) (hd : g 0 ≤ D)
    (ht : gainAt r m * (D - 6.7809) ≤ C) :
    -1 ≤ forecast r g m := by
  linarith only [closed_form r g m,hc,ht,mul_le_mul_of_nonneg_left hd hp]

def ratioAt (h : ℕ) : Path := fun i =>
  ((h : ℝ)+2*i-21)/((h : ℝ)+2*i+3)

def tol (h m : ℕ) : ℝ := 1 / (3 : ℝ)^(h-2+2*m)

def floorAt (h : ℕ) : ℝ := if h = 370 then 0.0464556 else 0.00002765
def ceilAt (h : ℕ) : ℝ := if h = 370 then 0.0464636 else 0.0062793

/-- u is the true score G/c on the chosen parity.
The coordinates below are the reported X intervals, scaled by 10^8. -/
def HeadBox (h : ℕ) (c u : ℝ) : Prop :=
  1 ≤ c ∧ c ≤ 1.000001 ∧ (
    (h = 370 ∧
      1787581352 * 226 * 227 ≤ 10^8 * 367 * 366 * (c*u) ∧
      10^8 * 367 * 366 * (c*u) ≤ 1787581622 * 226 * 227) ∨
    (h = 371 ∧
      1785127055 * 226 * 227 ≤ 10^8 * 368 * 367 * (c*u) ∧
      10^8 * 368 * 367 * (c*u) ≤ 1786771036 * 226 * 227))

theorem head_room {h : ℕ} {c u : ℝ} (a : HeadBox h c u) :
    370 ≤ h ∧ 0 < floorAt h ∧
    floorAt h + 2/10^12 < u - 6.7809 ∧
    u - 6.7809 < ceilAt h - 2/10^12 := by
  obtain ⟨l,r,⟨v,x,y⟩|⟨v,x,y⟩⟩ := a <;> subst h <;>
    norm_num [floorAt,ceilAt] at *
  all_goals
    constructor
    · by_contra! w
      have t := mul_le_mul_of_nonneg_left w (show 0 ≤ c by linarith)
      linarith
    · by_contra! w
      have t := mul_le_mul_of_nonneg_left w (show 0 ≤ c by linarith)
      linarith

theorem ratio_bounds {h : ℕ} (hh : 370 ≤ h) (i : ℕ) :
    1/2 ≤ ratioAt h i ∧ ratioAt h i < 1 := by
  have j : (370:ℝ) ≤ h := by exact_mod_cast hh
  have u : 0 ≤ (i:ℝ) := by positivity
  have d : 0 < (h:ℝ)+2*i+3 := by linarith
  unfold ratioAt
  exact ⟨(le_div_iff₀ d).mpr (by linarith), (div_lt_iff₀ d).mpr (by linarith)⟩

theorem tol_bound {h : ℕ} (hh : 370 ≤ h) (m : ℕ) :
    tol h m ≤ gainAt (ratioAt h) m / 10^12 := by
  induction m with
  | zero =>
    simp only [gainAt,Finset.range_zero,Finset.prod_empty,tol,Nat.mul_zero,Nat.add_zero]
    apply one_div_le_one_div_of_le (by norm_num)
    have step : (10:ℝ)^12 ≤ 3^26 := by norm_num
    exact step.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  | succ m ih =>
    have e : tol h (m+1) = tol h m / 9 := by
      unfold tol
      rw [show h-2+2*(m+1)=h-2+2*m+2 by omega,pow_add]
      ring
    rw [e,show gainAt (ratioAt h) (m+1) =
        gainAt (ratioAt h) m * ratioAt h m from Finset.prod_range_succ _ _]
    have pos : 0 < tol h m := by unfold tol; positivity
    have r := (ratio_bounds hh m).1
    have p : 0 < gainAt (ratioAt h) m := by linarith
    linarith only [ih,pos,mul_le_mul_of_nonneg_left r p.le]

/-- Endpoint observations alone control the entire coherent forecast error.
The true readings u and the chosen readings g are in units of G/c. -/
theorem paired {h m : ℕ} {c : ℝ} {u g : Path}
    (a : HeadBox h c (u 0))
    (e : |g 0 - u 0| ≤ tol h 0) (f : |g m - u m| ≤ tol h m) :
    floorAt h * gainAt (ratioAt h) m < u m - 1 - forecast (ratioAt h) g m ∧
    u m - 1 - forecast (ratioAt h) g m < ceilAt h * gainAt (ratioAt h) m := by
  obtain ⟨hh,_,lo,up⟩ := head_room a
  have p : 0 < gainAt (ratioAt h) m :=
    gainAt_pos (m := m) (fun i _ => by
      obtain ⟨l,r⟩ := ratio_bounds hh i
      exact ⟨by linarith,r⟩) le_rfl
  have head := e.trans (tol_bound hh 0)
  rw [show gainAt (ratioAt h) 0 = 1 by simp [gainAt]] at head
  obtain ⟨e1,e2⟩ := abs_le.mp head
  obtain ⟨f1,f2⟩ := abs_le.mp (f.trans (tol_bound hh m))
  constructor
  · linarith only [closed_form (ratioAt h) g m,f2,
      mul_le_mul_of_nonneg_right e1 p.le,mul_lt_mul_of_pos_right lo p]
  · linarith only [closed_form (ratioAt h) g m,f1,
      mul_le_mul_of_nonneg_right e2 p.le,mul_lt_mul_of_pos_right up p]

/-- End-to-end sign implication from the reported head, the two observation
tolerances and the interval trigger. No intermediate sign assumption. -/
theorem conditional_sign {h m : ℕ} {c C D : ℝ} {u g : Path}
    (a : HeadBox h c (u 0))
    (e : |g 0 - u 0| ≤ tol h 0) (f : |g m - u m| ≤ tol h m)
    (hc : C ≤ g m) (hd : g 0 ≤ D)
    (ht : gainAt (ratioAt h) m * (D-6.7809) ≤ C) :
    0 < u m := by
  obtain ⟨hh,hp,_,_⟩ := head_room a
  have p : 0 < gainAt (ratioAt h) m :=
    gainAt_pos (m := m) (fun i _ => by
      obtain ⟨l,r⟩ := ratio_bounds hh i
      exact ⟨by linarith,r⟩) le_rfl
  linarith only [(paired a e f).1,interval_trigger p.le hc hd ht,mul_pos hp p]

#print axioms closed_form
#print axioms interval_trigger
#print axioms head_room
#print axioms ratio_bounds
#print axioms tol_bound
#print axioms paired
#print axioms conditional_sign
end
end Periodic.Corridor
