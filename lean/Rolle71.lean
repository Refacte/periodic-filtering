/- Weighted Rolle theorem for the actual lag-three coefficient.

The finite-set statements are uniform over all sets of positive zeros and
over every choice of multiplicities witnessed by ordinary iterated derivatives.
The auxiliary spectral moments are related to derivatives inside this file.
A double root at zero is accounted for by the first two vanishing moments,
without needing to show that no higher moment vanishes there.

lagAlternating deduces saturation and simplicity from ordered alternating
signs. The argument never assumes separation of exponents in the upper bound.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace FilterRolle
open Real Finset

abbrev Weight := ℝ → ℝ
abbrev Family := Weight → ℝ → ℝ
def shift (b : ℝ) (w : Weight) : Weight := fun r => (b-r)*w r
def jet (k : ℕ) (w : Weight) : Weight := fun r => r^k*w r

/-- A zero with the indicated number of vanishing spectral moments. -/
def Van (Y : Family) (w : Weight) (x : ℝ) (m : ℕ) : Prop :=
  ∀ k < m, Y (jet k w) x = 0

/-- Ordered distinct zero sites, with a positive multiplicity at each site. -/
inductive Chain (Y : Family) (w : Weight) : ℝ → ℕ → Prop
  | last {x : ℝ} {k : ℕ} (h : Van Y w x (k+1)) : Chain Y w x (k+1)
  | more {x y : ℝ} {k n : ℕ} (h : Van Y w x (k+1)) (lt : x < y)
      (rest : Chain Y w y n) : Chain Y w x (n+k+1)

private theorem jetZero (w : Weight) : jet 0 w = w := by
  funext a
  simp [jet]

private theorem root {Y : Family} {w : Weight} {x : ℝ} {k : ℕ}
    (h : Van Y w x (k+1)) : Y w x = 0 := by
  simpa only [jetZero] using h 0 (by omega)

private theorem single {Y : Family} {w : Weight} {x : ℝ}
    (h : Y w x = 0) : Van Y w x 1 := by
  intro k hk
  have hz : k = 0 := by omega
  simpa only [hz, jetZero] using h

private theorem first {Y : Family} {w : Weight} {x : ℝ} {n : ℕ}
    (h : Chain Y w x n) : Y w x = 0 := by
  cases h with
  | last h => exact root h
  | more h _ _ => exact root h

structure Rules (Y : Family) : Prop where
  derivative (w : Weight) (b x : ℝ) :
    HasDerivAt (fun t => exp (b*t)*Y w t) (exp (b*x)*Y (shift b w) x) x
  linear (w : Weight) (b x : ℝ) (k : ℕ) :
    Y (jet k (shift b w)) x = b*Y (jet k w) x - Y (jet (k+1) w) x

variable {Y : Family} {w : Weight} {x y : ℝ} {n k : ℕ}

private theorem lose (r : Rules Y) (b : ℝ) (h : Van Y w x (k+1)) :
    Van Y (shift b w) x k := by
  intro j hj
  rw [r.linear, h j (by omega), h (j+1) (by omega)]
  ring

private theorem between (r : Rules Y) (b : ℝ) (h : x < y) (hx : Y w x = 0)
    (hy : Y w y = 0) : ∃ z, x < z ∧ z < y ∧ Y (shift b w) z = 0 := by
  have hc : Continuous (fun t => exp (b*t)*Y w t) :=
    continuous_iff_continuousAt.mpr fun t => (r.derivative w b t).continuousAt
  obtain ⟨z, hz, hzero⟩ := exists_hasDerivAt_eq_zero h hc.continuousOn
    (by simp [hx, hy]) (fun t _ => r.derivative w b t)
  exact ⟨z, hz.1, hz.2, (mul_eq_zero.mp hzero).resolve_left (exp_ne_zero _)⟩

private theorem descend (r : Rules Y) (b : ℝ) (h : Chain Y w x n) :
    n = 1 ∨ ∃ z, x ≤ z ∧ Chain Y (shift b w) z (n-1) := by
  induction h with
  | @last x k h =>
    cases k with
    | zero => exact .inl rfl
    | succ k => exact .inr ⟨x, le_rfl, .last (lose r b h)⟩
  | @more x y k n h lt rest ih =>
    obtain ⟨z, hx, hy, hz⟩ := between r b lt (root h) (first rest)
    have mid : Chain Y (shift b w) z n := by
      rcases ih with h1 | ⟨u, hu, hc⟩
      · rw [h1]
        exact .last (single hz)
      · have hn : 0 < n := by cases rest <;> omega
        have hmid := Chain.more (single hz) (hy.trans_le hu) hc
        rw [show n-1+0+1 = n by omega] at hmid
        exact hmid
    right
    cases k with
    | zero => exact ⟨z, hx.le, mid⟩
    | succ k => exact ⟨x, le_rfl, .more (lose r b h) hx mid⟩

variable {ι : Type}

def annihilator (β : ι → ℝ) (s : Finset ι) (w : Weight) : Weight :=
  fun a => (∏ i ∈ s, (β i - a)^2) * w a

private theorem bound (r : Rules Y) (β : ι → ℝ) (s : Finset ι)
    (final : ∀ t, 0 < Y (jet 1 (annihilator β s w)) t)
    (h : Chain Y w x n) : n ≤ 2*s.card+1 := by
  classical
  induction s using Finset.induction_on generalizing w x n with
  | empty =>
    rcases descend r 0 h with h1 | ⟨z, _, hz⟩
    · omega
    · have hzero := first hz
      have hid := r.linear w 0 z 0
      have hp := final z
      have he : annihilator β ∅ w = w := by funext a; simp [annihilator]
      rw [he] at hp
      rw [jetZero, zero_mul, zero_sub, Nat.zero_add] at hid
      rw [hzero] at hid
      linarith
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    rcases descend r (β i) h with h1 | ⟨y, _, hy⟩
    · omega
    rcases descend r (β i) hy with h2 | ⟨z, _, hz⟩
    · omega
    have hid : annihilator β (insert i s) w =
        annihilator β s (shift (β i) (shift (β i) w)) := by
      funext a
      simp only [annihilator, prod_insert hi, shift]
      ring
    rw [hid] at final
    have hc := ih final hz
    omega

/-- Two zero moments at 0 remove two from the total zero budget. -/
theorem sharp (r : Rules Y) (β : ι → ℝ) (s : Finset ι)
    (final : ∀ t, 0 < Y (jet 1 (annihilator β s w)) t)
    (atZero : Van Y w 0 2) (positive : 0 < x) (h : Chain Y w x n) :
    n ≤ 2*s.card - 1 := by
  have hb := bound r β s final (Chain.more atZero positive h)
  omega

def atom (a c : ℝ) : Family := fun w t => (c*w a)*exp (-a*t)

private theorem atomRules (a c : ℝ) : Rules (atom a c) where
  derivative w b x := by
    have h := (((hasDerivAt_id' x).const_mul b).exp).mul
      ((((hasDerivAt_id' x).const_mul (-a)).exp).const_mul (c*w a))
    convert h using 1
    simp only [atom, shift]
    ring
  linear w b x k := by
    simp only [atom, jet, shift, pow_succ]
    ring

private theorem combine {Z : Family} (h : Rules Y) (g : Rules Z) :
    Rules (fun w t => Y w t + Z w t) where
  derivative w b x := by
    simp only [mul_add]
    exact (h.derivative w b x).add (g.derivative w b x)
  linear w b x k := by
    rw [h.linear, g.linear]
    ring

private theorem summed (s : Finset ι) (A : ι → Family) (h : ∀ i, Rules (A i)) :
    Rules (fun w t => ∑ i ∈ s, A i w t) where
  derivative w b x := by
    simp only [mul_sum]
    exact HasDerivAt.fun_sum (fun i _ => (h i).derivative w b x)
  linear w b x k := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (h i).linear w b x k

def pole (ω g : ℝ) : Family := fun w t =>
  atom 0 (g * (1 - 2/√3)) w t +
  atom (√3*ω/3) (g*(2/√3)) w t +
  atom (13*ω/12) (g*(-11/6)) w t +
  atom (19*ω/12) (g*(5/6)) w t

def bank (s : Finset ι) (ω g : ι → ℝ) : Family :=
  fun w t => ∑ i ∈ s, pole (ω i) (g i) w t

private theorem bankRules (s : Finset ι) (ω g : ι → ℝ) : Rules (bank s ω g) :=
  summed s (fun i => pole (ω i) (g i)) fun _ =>
    combine (combine (combine (atomRules _ _) (atomRules _ _)) (atomRules _ _))
      (atomRules _ _)

private theorem bankOrigin (s : Finset ι) (ω g : ι → ℝ) :
    Van (bank s ω g) (fun _ => 1) 0 2 := by
  intro k hk
  unfold bank
  apply sum_eq_zero
  intro i _
  have h3 : 0 < √3 := by positivity
  rcases (show k = 0 ∨ k = 1 by omega) with h|h
  · simp only [h, jetZero, pole, atom, mul_zero, exp_zero]
    ring
  · simp only [h, jet, pow_one, pole, atom, mul_zero, exp_zero]
    field_simp
    ring

private theorem bankEnd (s : Finset ι) (ω g : ι → ℝ)
    (hne : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hg : ∀ i ∈ s, 0 < g i) (t : ℝ) :
    0 < bank s ω g (jet 1 (annihilator (fun i => 13*ω i/12) s (fun _ => 1))) t := by
  let β : ι → ℝ := fun i => 13*ω i/12
  let w := jet 1 (annihilator β s (fun _ => 1))
  have h0 : w 0 = 0 := by simp [w, jet]
  have hβ (i : ι) (hi : i ∈ s) : w (13*ω i/12) = 0 := by
    have hz : (∏ j ∈ s, (β j - β i)^2) = 0 :=
      prod_eq_zero hi (by simp)
    change w (β i) = 0
    simp [w, jet, annihilator, hz]
  have hw (r : ℝ) (hr : 0 < r) : 0 ≤ w r := by
    have hp : 0 ≤ ∏ i ∈ s, (β i - r)^2 := prod_nonneg fun _ _ => sq_nonneg _
    simp only [w, jet, annihilator, pow_one, mul_one]
    exact mul_nonneg hr.le hp
  change 0 < ∑ i ∈ s, pole (ω i) (g i) w t
  apply sum_pos'
  · intro i hi
    have h1 := hω i hi
    have h2 := hg i hi
    have h3 := hw (√3*ω i/3) (by positivity)
    have h4 := hw (19*ω i/12) (by positivity)
    simp only [pole, atom, h0, hβ i hi, mul_zero, zero_mul, zero_add, add_zero]
    positivity
  · obtain ⟨i, hi, hmin⟩ := s.exists_min_image ω hne
    refine ⟨i, hi, ?_⟩
    have h1 := hω i hi
    have h2 := hg i hi
    have h3 : 0 < w (√3*ω i/3) := by
      have hl : √3 < 2 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
      simp only [w, jet, annihilator, pow_one, mul_one]
      apply mul_pos (by positivity)
      apply prod_pos
      intro j hj
      apply pow_pos
      unfold β
      nlinarith [hmin j hj]
    have h4 := hw (19*ω i/12) (by positivity)
    simp only [pole, atom, h0, hβ i hi, mul_zero, zero_mul, zero_add, add_zero]
    exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

/-- Here gᵢ = 3 cᵢ / ωᵢ for the physical gains cᵢ.
The family with unit weight is T w₃(T). -/
theorem filterSharp (s : Finset ι) (ω g : ι → ℝ)
    (hne : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hg : ∀ i ∈ s, 0 < g i)
    (positive : 0 < x) (h : Chain (bank s ω g) (fun _ => 1) x n) :
    n ≤ 2*s.card - 1 :=
  sharp (bankRules s ω g) (fun i => 13*ω i/12) s (bankEnd s ω g hne hω hg)
    (bankOrigin s ω g) positive h

private theorem momentDerivative (r : Rules Y) (w : Weight) (x : ℝ) (k : ℕ) :
    iteratedDeriv k (Y w) x = (-1:ℝ)^k * Y (jet k w) x := by
  induction k generalizing w with
  | zero => rw [iteratedDeriv_zero, jetZero, pow_zero, one_mul]
  | succ k ih =>
    have hd : deriv (Y w) = Y (shift 0 w) := by
      funext z
      have h := r.derivative w 0 z
      simp only [zero_mul, exp_zero, one_mul] at h
      exact h.deriv
    rw [iteratedDeriv_succ', hd, ih, r.linear, pow_succ]
    ring

private theorem extract (r : Rules Y) (t : Finset ℝ) (μ : ℝ → ℕ)
    (hne : t.Nonempty) (hm : ∀ x ∈ t, 0 < μ x)
    (hz : ∀ x ∈ t, ∀ k < μ x, iteratedDeriv k (Y w) x = 0) :
    ∃ x ∈ t, Chain Y w x (∑ u ∈ t, μ u) := by
  classical
  induction t using Finset.strongInductionOn
  rename_i t ih
  let a := t.min' hne
  have ha : a ∈ t := min'_mem t hne
  have hμ := hm a ha
  have hv : Van Y w a (μ a - 1 + 1) := by
    intro k hk
    have h := hz a ha k (by omega)
    rw [momentDerivative r] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (by norm_num))
  refine ⟨a, ha, ?_⟩
  rw [← sum_erase_add _ _ ha]
  by_cases he : (t.erase a).Nonempty
  · obtain ⟨b, hb, hc⟩ := ih (t.erase a) (erase_ssubset ha) he
      (fun u hu => hm u (mem_erase.mp hu).2) (fun u hu => hz u (mem_erase.mp hu).2)
    have hlt : a < b :=
      lt_of_le_of_ne (min'_le t _ (mem_erase.mp hb).2) (Ne.symm (mem_erase.mp hb).1)
    have step := Chain.more hv hlt hc
    rw [Nat.add_assoc, Nat.sub_add_cancel hμ] at step
    exact step
  · rw [not_nonempty_iff_eq_empty.mp he, sum_empty, zero_add]
    have h := Chain.last hv
    rw [Nat.sub_add_cancel hμ] at h
    exact h

/-- Finite-set form. Each selected positive site contributes its assigned number
of vanishing ordinary derivatives, starting with order zero. -/
theorem multiplicityBound (s : Finset ι) (ω g : ι → ℝ)
    (hne : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hg : ∀ i ∈ s, 0 < g i)
    (t : Finset ℝ) (μ : ℝ → ℕ) (hp : ∀ x ∈ t, 0 < x) (hm : ∀ x ∈ t, 0 < μ x)
    (hz : ∀ x ∈ t, ∀ k < μ x, iteratedDeriv k (bank s ω g (fun _ => 1)) x = 0) :
    (∑ u ∈ t, μ u) ≤ 2*s.card - 1 := by
  by_cases ht : t.Nonempty
  · obtain ⟨x, hx, hc⟩ := extract (bankRules s ω g) t μ ht hm hz
    exact filterSharp s ω g hne hω hg (hp x hx) hc
  · simp [not_nonempty_iff_eq_empty.mp ht]

/-- Distinct positive roots. -/
theorem distinctBound (s : Finset ι) (ω g : ι → ℝ)
    (hne : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hg : ∀ i ∈ s, 0 < g i)
    (t : Finset ℝ) (hp : ∀ x ∈ t, 0 < x)
    (hz : ∀ x ∈ t, bank s ω g (fun _ => 1) x = 0) :
    t.card ≤ 2*s.card - 1 := by
  have hd := multiplicityBound s ω g hne hω hg t (fun _ => 1) hp (by simp)
    (by
      intro u hu k hk
      have eq : k = 0 := Nat.lt_one_iff.mp hk
      rw [eq, iteratedDeriv_zero]
      exact hz u hu)
  simpa using hd

/-- Lag-three coefficient of a single rate, defined on positive z.
Lean's value at zero is irrelevant. -/
def W (z : ℝ) : ℝ :=
  (1 - 2/√3 + (2/√3)*exp (-√3*(z/3)) -
    (11/6)*exp (-13*(z/3)/4) + (5/6)*exp (-19*(z/3)/4)) / (z/3)

/-- The physical mixture, with actual gains c. -/
def lagThree (s : Finset ι) (ω c : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ s, c i * W (ω i*t)

private theorem bankIdent (s : Finset ι) (ω c : ι → ℝ) (hω : ∀ i ∈ s, 0 < ω i) :
    bank s ω (fun i => 3*c i/ω i) (fun _ => 1) = fun t => t * lagThree s ω c t := by
  funext t
  by_cases ht : t = 0
  · rw [ht, zero_mul]
    exact root (k := 1) (bankOrigin _ _ _)
  unfold bank lagThree
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have h1 := hω i hi
  have h3 : 0 < √3 := by positivity
  simp only [pole, atom, W, mul_one, neg_zero, zero_mul, exp_zero]
  rw [show -(√3*ω i/3)*t = -√3*(ω i*t/3) by ring,
      show -(13*ω i/12)*t = -13*(ω i*t/3)/4 by ring,
      show -(19*ω i/12)*t = -19*(ω i*t/3)/4 by ring]
  field_simp
  ring

private theorem lagSmooth (s : Finset ι) (ω c : ι → ℝ)
    (hω : ∀ i ∈ s, 0 < ω i) (positive : 0 < x) (k : ℕ) :
    ContDiffAt ℝ k (lagThree s ω c) x := by
  unfold lagThree
  apply ContDiffAt.sum
  intro i hi
  have h1 := hω i hi
  unfold W
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.div
  · fun_prop (disch := positivity)
  · fun_prop (disch := positivity)
  · positivity

/-- Direct theorem for w₃(T), counting ordinary multiplicity at every selected
positive root. No separation, genericity or distinctness is assumed. -/
theorem lagMultiplicity (s : Finset ι) (ω c : ι → ℝ)
    (hne : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hc : ∀ i ∈ s, 0 < c i)
    (t : Finset ℝ) (μ : ℝ → ℕ) (hp : ∀ x ∈ t, 0 < x) (hm : ∀ x ∈ t, 0 < μ x)
    (hz : ∀ x ∈ t, ∀ k < μ x, iteratedDeriv k (lagThree s ω c) x = 0) :
    (∑ u ∈ t, μ u) ≤ 2*s.card - 1 := by
  apply multiplicityBound s ω (fun i => 3*c i/ω i) hne hω _ t μ hp hm
  · intro u hu j hj
    rw [bankIdent s ω c hω,
      iteratedDeriv_fun_mul (f := fun a : ℝ => a) contDiffAt_id (lagSmooth s ω c hω (hp u hu) j)]
    apply sum_eq_zero
    intro i _
    rw [hz u hu (j-i) (by omega), mul_zero]
  · intro i hi
    exact div_pos (mul_pos (by norm_num) (hc i hi)) (hω i hi)

/-- Direct theorem for all distinct positive roots of w₃(T). -/
theorem lagDistinct (s : Finset ι) (ω c : ι → ℝ)
    (hne : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hc : ∀ i ∈ s, 0 < c i)
    (t : Finset ℝ) (hp : ∀ x ∈ t, 0 < x)
    (hz : ∀ x ∈ t, lagThree s ω c x = 0) :
    t.card ≤ 2*s.card - 1 := by
  have hd := lagMultiplicity s ω c hne hω hc t (fun _ => 1) hp (by simp)
    (by
      intro u hu j hj
      rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]
      exact hz u hu)
  simpa using hd

/-- A sharp list of distinct positive roots is exhaustive and all are simple. -/
theorem lagSaturated (s : Finset ι) (ω c : ι → ℝ)
    (hne : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hc : ∀ i ∈ s, 0 < c i)
    (t : Finset ℝ) (hp : ∀ u ∈ t, 0 < u) (hz : ∀ u ∈ t, lagThree s ω c u = 0)
    (ht : t.card = 2*s.card - 1) {a : ℝ} (ha : 0 < a) (hroot : lagThree s ω c a = 0) :
    a ∈ t ∧ deriv (lagThree s ω c) a ≠ 0 := by
  classical
  have hin : a ∈ t := by
    by_contra hout
    have hb := lagDistinct s ω c hne hω hc (insert a t)
      (by
        intro u hu
        rcases mem_insert.mp hu with e|e
        · rwa [e]
        · exact hp u e)
      (by
        intro u hu
        rcases mem_insert.mp hu with e|e
        · rwa [e]
        · exact hz u e)
    rw [card_insert_of_notMem hout] at hb
    omega
  refine ⟨hin, ?_⟩
  intro hd
  let μ : ℝ → ℕ := fun u => 1 + if u = a then 1 else 0
  have hm (u : ℝ) (_ : u ∈ t) : 0 < μ u := by unfold μ; omega
  have hj (u : ℝ) (hu : u ∈ t) (j : ℕ) (hj : j < μ u) :
      iteratedDeriv j (lagThree s ω c) u = 0 := by
    by_cases e : u = a
    · subst u
      simp [μ] at hj
      rcases (show j = 0 ∨ j = 1 by omega) with h|h
      · rw [h, iteratedDeriv_zero, hroot]
      · rw [h, iteratedDeriv_one, hd]
    · simp [μ, e] at hj
      rw [hj, iteratedDeriv_zero]
      exact hz u hu
  have hb := lagMultiplicity s ω c hne hω hc t μ hp hm hj
  simp [μ, sum_add_distrib, hin] at hb
  omega

/-- A finite list of 2n positive increasing tests of alternating sign
certifies 2n−1 distinct roots, exhaustiveness and simplicity. -/
theorem lagAlternating (s : Finset ι) (ω c : ι → ℝ)
    (hne : s.Nonempty) (hω : ∀ i ∈ s, 0 < ω i) (hc : ∀ i ∈ s, 0 < c i)
    (p : ℕ → ℝ) {m : ℕ} (hm : m = 2*s.card - 1)
    (hp : ∀ i ≤ m, 0 < p i)
    (inc : ∀ i j, i < j → j ≤ m → p i < p j)
    (alt : ∀ i < m, lagThree s ω c (p i) * lagThree s ω c (p (i+1)) < 0) :
    ∃ t : Finset ℝ, t.card = m ∧
      (∀ u : ℝ, u ∈ t ↔ 0 < u ∧ lagThree s ω c u = 0) ∧
      (∀ u ∈ t, deriv (lagThree s ω c) u ≠ 0) ∧
      (∀ i < m, ∃ u ∈ t, p i < u ∧ u < p (i+1)) := by
  classical
  have hex (i : ℕ) : ∃ u : ℝ, i < m →
      u ∈ Set.Ioo (p i) (p (i+1)) ∧ lagThree s ω c u = 0 := by
    by_cases hi : i < m
    · have hcont : ContinuousOn (lagThree s ω c) (Set.Icc (p i) (p (i+1))) := by
        intro z hz
        exact (lagSmooth s ω c hω ((hp i hi.le).trans_le hz.1) 1).continuousAt.continuousWithinAt
      have hle := (inc i (i+1) (by omega) hi).le
      have hi0 : (0:ℝ) ∈ lagThree s ω c '' Set.Ioo (p i) (p (i+1)) := by
        rcases mul_neg_iff.mp (alt i hi) with h|h
        · exact intermediate_value_Ioo' hle hcont ⟨h.2, h.1⟩
        · exact intermediate_value_Ioo hle hcont h
      obtain ⟨u, hu, hz⟩ := hi0
      exact ⟨u, fun _ => ⟨hu,hz⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  let f (i : ℕ) := Classical.choose (hex i)
  have hf (i : ℕ) (hi : i < m) :
      f i ∈ Set.Ioo (p i) (p (i+1)) ∧ lagThree s ω c (f i) = 0 :=
    Classical.choose_spec (hex i) hi
  have hi : StrictMonoOn f (↑(range m) : Set ℕ) := by
    intro i hi j hj hij
    have hx := mem_range.mp hi
    have hy := mem_range.mp hj
    have hle : p (i+1) ≤ p j := by
      rcases (show i+1 ≤ j by omega).eq_or_lt with e|e
      · rw [e]
      · exact (inc _ _ e hy.le).le
    exact ((hf i hx).1.2.trans_le hle).trans (hf j hy).1.1
  let t := (range m).image f
  have ht : t.card = m := (card_image_of_injOn hi.injOn).trans (card_range _)
  have ht0 (u : ℝ) (hu : u ∈ t) : 0 < u ∧ lagThree s ω c u = 0 := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    have hn := mem_range.mp hi
    exact ⟨(hp i hn.le).trans (hf i hn).1.1, (hf i hn).2⟩
  have hs := fun {u : ℝ} => lagSaturated s ω c hne hω hc t
    (fun u hu => (ht0 u hu).1) (fun u hu => (ht0 u hu).2) (ht.trans hm) (a := u)
  refine ⟨t, ht, ?_, ?_, ?_⟩
  · exact fun u => ⟨ht0 u, fun h => (hs h.1 h.2).1⟩
  · exact fun u hu => (hs (ht0 u hu).1 (ht0 u hu).2).2
  · exact fun i hi => ⟨f i, mem_image_of_mem f (mem_range.mpr hi), (hf i hi).1⟩

/-- The two analytic envelope inequalities used by the geometric example. -/
def Envelope : Prop := ∀ z : ℝ, 0 < z → |W z| ≤ 55*z/96 ∧ |W z| ≤ 3/z

private theorem tails (env : Envelope) {i : ℕ} (hi : i < n) {a : ℝ} (ha : 0 < a) :
    |(∑ j ∈ range n, W (64^j * (a / 64^i))) - W a| ≤ (55*a/96 + 3/a)/63 := by
  let A : ℝ := 55*a/96/64^i
  let B : ℝ := 3/a*64^i
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  let u := fun j : ℕ => W (64^j * (a / 64^i)) - if j = i then W a else 0
  have hsum : (∑ j ∈ range n, u j) =
      (∑ j ∈ range n, W (64^j * (a / 64^i))) - W a := by
    simp only [u, sum_sub_distrib, sum_ite_eq', mem_range, hi, if_true]
  rw [← hsum]
  apply (abs_sum_le_sum_abs u (range n)).trans
  have he (j : ℕ) (_ : j ∈ range n) : |u j| ≤
      (if j < i then A * 64^j else 0) + (if i < j then B * (1/64)^j else 0) := by
    obtain ⟨hlo,hhi⟩ := env (64^j * (a / 64^i)) (by positivity)
    rcases lt_trichotomy j i with h|h|h
    · simp only [u, if_neg h.ne, sub_zero, if_pos h, if_neg h.not_gt, add_zero]
      apply hlo.trans_eq
      unfold A
      ring
    · subst j
      have he : (64:ℝ)^i * (a / 64^i) = a := by field_simp
      simp [u, he]
    · simp only [u, if_neg h.ne', sub_zero, if_pos h, if_neg h.not_gt, zero_add]
      apply hhi.trans_eq
      unfold B
      rw [one_div_pow]
      field_simp
  apply (sum_le_sum he).trans
  rw [sum_add_distrib, ← sum_filter, ← sum_filter]
  have hleft : (range n).filter (fun j => j < i) = range i := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have hright : (range n).filter (fun j => i < j) = Ico (i+1) n := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hleft, hright, ← mul_sum, ← mul_sum]
  have hl : (∑ j ∈ range i, (64:ℝ)^j) ≤ 64^i/63 := by
    linarith [geom_sum_mul (64:ℝ) i]
  have hr : (∑ j ∈ Ico (i+1) n, (1/64:ℝ)^j) ≤ (1/64:ℝ)^i/63 := by
    have hg := geom_sum_Ico_mul (1/64:ℝ) (show i+1 ≤ n by omega)
    rw [pow_succ] at hg
    linarith [show 0 < (1/64:ℝ)^n by positivity]
  apply (add_le_add (mul_le_mul_of_nonneg_left hl hA.le)
    (mul_le_mul_of_nonneg_left hr hB.le)).trans_eq
  unfold A B
  rw [one_div_pow]
  field_simp


/-- The alternating test sequence, valid for indices from 0 through 2n−1. -/
def test64 (n j : ℕ) : ℝ :=
  (if j%2 = 0 then 1 else 5) * 64^(j/2) / 64^(n-1)

private theorem testMono (n : ℕ) : StrictMono (test64 n) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold test64
  apply div_lt_div_of_pos_right _ (by positivity)
  by_cases hi : i%2 = 0
  · rw [if_pos hi, if_neg (show (i+1)%2 ≠ 0 by omega), show (i+1)/2 = i/2 by omega]
    linarith [show 0 < (64:ℝ)^(i/2) by positivity]
  · rw [if_neg hi, if_pos (show (i+1)%2 = 0 by omega), show (i+1)/2 = i/2+1 by omega, pow_succ]
    linarith [show 0 < (64:ℝ)^(i/2) by positivity]

private theorem testSign (env : Envelope) (h1 : 13/100 < W 1) (h5 : W 5 < -58/1000)
    {g : ℝ} (hg : 0 < g) {i : ℕ} (hi : i ≤ 2*n-1) (hn : 0 < n) :
    (i%2 = 0 → 0 < lagThree (range n) (fun j => 64^j) (fun _ => g) (test64 n i)) ∧
    (i%2 ≠ 0 → lagThree (range n) (fun j => 64^j) (fun _ => g) (test64 n i) < 0) := by
  let a : ℝ := if i%2 = 0 then 1 else 5
  have ha : 0 < a := by unfold a; split <;> norm_num
  let j := n-1-i/2
  have hj : j < n := by unfold j; omega
  have htest : test64 n i = a / 64^j := by
    change a * 64^(i/2) / 64^(n-1) = _
    rw [show n-1 = i/2 + j by unfold j; omega, pow_add]
    field_simp
  have hu := abs_le.mp (tails env hj ha)
  unfold lagThree
  rw [htest, ← mul_sum]
  constructor
  · intro he
    apply mul_pos hg
    rw [show a = 1 by simp [a, he]] at hu ⊢
    linarith [hu.1]
  · intro he
    apply mul_neg_of_pos_of_neg hg
    rw [show a = 5 by simp [a, he]] at hu ⊢
    linarith [hu.2]

/-- Conditional sharpness at every n. The only scalar inputs are the two
global bounds in Envelope and the numerical margins W(1), W(5). -/
theorem attain64 (env : Envelope) (h1 : 13/100 < W 1) (h5 : W 5 < -58/1000)
    (hn : 0 < n) {g : ℝ} (hg : 0 < g) :
    ∃ t : Finset ℝ, t.card = 2*n-1 ∧
      (∀ u : ℝ, u ∈ t ↔ 0 < u ∧ lagThree (range n) (fun j => 64^j) (fun _ => g) u = 0) ∧
      (∀ u ∈ t, deriv (lagThree (range n) (fun j => 64^j) (fun _ => g)) u ≠ 0) ∧
      (∀ i < 2*n-1, ∃ u ∈ t, test64 n i < u ∧ u < test64 n (i+1)) := by
  apply lagAlternating (range n) (fun j => 64^j) (fun _ => g)
    ⟨0, mem_range.mpr hn⟩ (by intros; positivity) (fun _ _ => hg) (test64 n)
    (by rw [card_range])
  · intro i _
    unfold test64
    split <;> positivity
  · exact fun _ _ hij _ => testMono n hij
  · intro i hi
    have hx := testSign env h1 h5 hg hi.le hn
    have hy := testSign env h1 h5 hg (show i+1 ≤ 2*n-1 by omega) hn
    by_cases he : i%2 = 0
    · exact mul_neg_of_pos_of_neg (hx.1 he) (hy.2 (by omega))
    · exact mul_neg_of_neg_of_pos (hx.2 he) (hy.1 (by omega))

#print axioms sharp
#print axioms filterSharp
#print axioms multiplicityBound
#print axioms distinctBound
#print axioms lagMultiplicity
#print axioms lagDistinct
#print axioms lagSaturated
#print axioms lagAlternating
#print axioms attain64

end FilterRolle

