import Taut136
import Mathlib.Topology.Order.Compact

/-! Finite contact polygons. A quadratic minimum avoids differentiation
of the square root at zero. All sequences are indexed from zero. -/

open Finset Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1800000

abbrev Path := ℕ → ℝ

structure Polygon (T S : Path) (B : ℝ) (n : ℕ) (Y : Path) : Prop where
  start : Y 0 = S 0
  finish : Y n = S n + B
  lower : ∀ i ≤ n, S i ≤ Y i
  upper : ∀ i ≤ n, Y i ≤ S i+B
  forward : ∀ i < n, 0 ≤ inc Y i
  bends : contact T S Y B n

def energy (T Y : Path) (n : ℕ) := ∑ i ∈ range n, (inc Y i)^2 / T i

def move (Y : Path) (i : ℕ) (a : ℝ) : Path :=
  fun j => Y j + if i+1 = j then a else 0

theorem change (T Y : Path) {n i : ℕ} (hi : i+1 < n) (a : ℝ) :
    energy T (move Y i a) n - energy T Y n =
      2*a*(inc Y i/T i-inc Y (i+1)/T (i+1)) +
      a^2*(1/T i + 1/T (i+1)) := by
  let A := (2*a*inc Y i + a^2)/T i
  let B := (-2*a*inc Y (i+1)+a^2)/T (i+1)
  have h : energy T (move Y i a) n - energy T Y n =
      ∑ j ∈ range n, ((if i=j then A else 0) + (if i+1=j then B else 0)) := by
    unfold energy
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    by_cases h : i=j
    · subst j
      simp [inc,move,A]
      ring
    by_cases k : i+1=j
    · subst j
      simp [inc,move,B]
      ring
    simp [inc,move,h,k]
  rw [h,sum_add_distrib]
  have v : i < n := by omega
  simp [v,hi,A,B]
  ring

theorem needs_up {d e r : ℝ} (hd : d < 0) (hr : 0 < r) (he : 0 ≤ e)
    (h : ∀ a : ℝ, 0 ≤ a → a ≤ e → 0 ≤ 2*a*d+a^2*r) : e = 0 := by
  by_contra hn
  let a := min e (-d/r)
  have ha : 0 < a := lt_min (lt_of_le_of_ne he (Ne.symm hn)) (div_pos (neg_pos.mpr hd) hr)
  have hb : a*r ≤ -d := (le_div_iff₀ hr).mp (min_le_right _ _)
  have z : 2*d+a*r < 0 := by linarith
  linarith only [mul_neg_of_pos_of_neg ha z, h a ha.le (min_le_left _ _)]

theorem rising {T S Y : Path} {B : ℝ} {n : ℕ} (ht : ∀ i < n, 0 < T i)
    (hs : ∀ i < n, S i ≤ S (i+1)) (lo : ∀ i ≤ n, S i ≤ Y i)
    (h0 : Y 0 = S 0) (hc : contact T S Y B n) : ∀ i < n, 0 ≤ inc Y i := by
  intro i
  induction i with
  | zero =>
    intro q
    exact sub_nonneg.mpr (h0.le.trans ((hs 0 q).trans (lo 1 q)))
  | succ i ih =>
    intro q
    by_contra! h
    have a : inc Y (i+1)/T (i+1) < inc Y i/T i :=
      lt_of_lt_of_le (div_neg_of_neg_of_pos h (ht _ q))
        (div_nonneg (ih (by omega)) (ht _ (by omega)).le)
    have b := (hc i q).2 a
    unfold inc at h
    linarith only [h,b,hs (i+1) q,lo (i+2) q]

theorem existence {T S : Path} {B : ℝ} {n : ℕ} (hn : 0 < n) (hb : 0 ≤ B)
    (ht : ∀ i < n, 0 < T i) (hs : ∀ i < n, S i ≤ S (i+1)) :
    ∃ Y, Polygon T S B n Y := by
  let L : Path := fun i => if i = n then S i + B else S i
  let U : Path := fun i => if i = 0 then S i else S i + B
  have ok : L ≤ U := by
    intro i
    by_cases e : i = n
    · subst i; simp [L,U,hn.ne']
    · simp [L,U,e]; split <;> linarith
  have cont : Continuous (fun y => energy T y n) := by
    unfold energy inc
    fun_prop
  obtain ⟨Y,y,minim⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc L U).Nonempty from ⟨L,le_rfl,ok⟩) cont.continuousOn
  have lo : ∀ i ≤ n, S i ≤ Y i := by
    intro i _
    apply le_trans _ (y.1 i)
    unfold L
    split <;> linarith
  have up : ∀ i ≤ n, Y i ≤ S i+B := by
    intro i _
    apply le_trans (y.2 i)
    unfold U
    split <;> linarith
  have h0 : Y 0 = S 0 := le_antisymm (by simpa [U] using y.2 0) (lo _ hn.le)
  have last : Y n = S n+B := le_antisymm (up _ le_rfl) (by simpa [L] using y.1 n)
  have c : contact T S Y B n := by
    intro i q
    let d := inc Y i / T i - inc Y (i+1) / T (i+1)
    let r := 1/T i + 1/T (i+1)
    have hr : 0 < r := by
      have u := ht i (by omega)
      have v := ht _ q
      unfold r
      positivity
    have h (a : ℝ) (l : S (i+1) ≤ Y (i+1)+a) (u : Y (i+1)+a ≤ S (i+1)+B) :
        0 ≤ 2*a*d+a^2*r := by
      have hmem : move Y i a ∈ Set.Icc L U := by
        constructor
        · intro j
          by_cases e : i+1 = j
          · subst j; simpa [L,move,q.ne] using l
          · simpa [move,e] using y.1 j
        · intro j
          by_cases e : i+1 = j
          · subst j; simpa [U,move] using u
          · simpa [move,e] using y.2 j
      unfold d r
      rw [← change T Y q a]
      exact sub_nonneg.mpr (minim hmem)
    have l := lo (i+1) q.le
    have u := up (i+1) q.le
    constructor
    · intro a
      have b : d < 0 := sub_neg.mpr a
      have z := needs_up b hr (sub_nonneg.mpr u)
        (fun x v w => h x (by linarith) (by linarith))
      linarith
    · intro a
      have b : -d < 0 := neg_neg_of_pos (sub_pos.mpr a)
      have z := needs_up b hr (sub_nonneg.mpr l) (by
        intro x v w
        linarith only [h (-x) (by linarith) (by linarith)])
      linarith
  exact ⟨Y,h0,last,lo,up,rising ht hs lo h0 c,c⟩

theorem compare {T S X Y : Path} {B : ℝ} {n : ℕ}
    (ht : ∀ i < n, 0 < T i)
    (px : Polygon T S B n X) (py : Polygon T S B n Y) :
    ∀ j ≤ n, Y j ≤ X j := by
  have climb : ∀ j < n, X j < Y j → X (j+1) < Y (j+1) ∧ inc X j < inc Y j := by
    intro j
    induction j with
    | zero =>
      intro _ h
      rw [px.start,py.start] at h
      exact False.elim (lt_irrefl _ h)
    | succ j ih =>
      intro hj h
      have prev : inc X j < inc Y j := by
        by_cases r : X j < Y j
        · exact (ih (by omega) r).2
        push Not at r
        unfold inc
        linarith
      have xu : X (j+1) < S (j+1)+B := h.trans_le (py.upper _ hj.le)
      have yl : S (j+1) < Y (j+1) := (px.lower _ hj.le).trans_lt h
      have a := le_of_not_gt (mt (px.bends j hj).1 xu.ne)
      have b := le_of_not_gt (mt (py.bends j hj).2 yl.ne')
      have mid := (div_lt_div_iff_of_pos_right (ht j (by omega))).mpr prev
      have t := (div_lt_div_iff_of_pos_right (ht _ hj)).mp
        (lt_of_le_of_lt a (lt_of_lt_of_le mid b))
      exact ⟨by unfold inc at t; linarith, t⟩
  intro i hi
  exact Nat.decreasingInduction (motive := fun j _ => Y j ≤ X j)
    (fun j hj ih => le_of_not_gt (fun h => (climb j hj h).1.not_ge ih))
    (py.finish.trans px.finish.symm).le hi

theorem unique {T S X Y : Path} {B : ℝ} {n : ℕ}
    (ht : ∀ i < n, 0 < T i)
    (px : Polygon T S B n X) (py : Polygon T S B n Y) :
    ∀ j ≤ n, X j = Y j := by
  intro j h
  exact le_antisymm (compare ht py px j h) (compare ht px py j h)

#print axioms change
#print axioms needs_up
#print axioms rising
#print axioms existence
#print axioms compare
#print axioms unique
end
end Periodic.Corridor
