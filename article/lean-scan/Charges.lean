import Realtime

/-! Dynamic operation counts. The recurrences below describe the branch costs
of the functional algorithm. They are a cost semantics, not part of the scan.
Fixed prices per branch are parameters, so any constant-time primitive deque
or fixed arithmetic tariff can be substituted. -/

open Filter136.Taut
namespace Periodic.Corridor
noncomputable section
set_option maxHeartbeats 1600000

structure Tariff where
  row : ℕ
  drop : ℕ
  keep : ℕ

def leftBill {Q} (a : Tariff) (o : Ops Q) (x w : ℝ) : ℕ → Q → ℕ
  | 0, _ => 0
  | fuel+1, t =>
    let p := o.popL t
    if w ≤ p.1.height x p.1.b then a.keep
    else a.drop + leftBill a o x w fuel p.2

def rightBill {Q} (a : Tariff) (o : Ops Q) (x w : ℝ) : ℕ → Q → ℕ
  | 0, _ => 0
  | fuel+1, t =>
    let p := o.popR t
    if p.1.height x p.1.a ≤ w then a.keep
    else a.drop + rightBill a o x w fuel p.2

theorem left_paid {Q} (a : Tariff) (o : Ops Q) {x w fuel t k r}
    (h : hitL o x w fuel t k = some r) :
    leftBill a o x w fuel t + k*a.drop = a.keep + r.drops*a.drop := by
  induction fuel generalizing t k with
  | zero => simp [hitL] at h
  | succ m ih =>
    by_cases g : w ≤ (o.popL t).1.height x (o.popL t).1.b
    · simp only [hitL,if_pos g,Option.some.injEq] at h
      subst r
      simp [leftBill,g]
    simp only [hitL,if_neg g] at h
    simp only [leftBill,if_neg g]
    rw [← ih h]
    ring

theorem right_paid {Q} (a : Tariff) (o : Ops Q) {x w fuel t k r}
    (h : hitR o x w fuel t k = some r) :
    rightBill a o x w fuel t + k*a.drop = a.keep + r.drops*a.drop := by
  induction fuel generalizing t k with
  | zero => simp [hitR] at h
  | succ m ih =>
    by_cases g : (o.popR t).1.height x (o.popR t).1.a ≤ w
    · simp only [hitR,if_pos g,Option.some.injEq] at h
      subst r
      simp [rightBill,g]
    simp only [hitR,if_neg g] at h
    simp only [rightBill,if_neg g]
    rw [← ih h]
    ring

def rowBill {Q} (a : Tariff) (o : Ops Q) (x t l u : ℝ) (fuel : ℕ) (e : Live Q) : ℕ :=
  let r := e.cap + (u-e.top)/(t-x)
  let cells := o.pushR ⟨e.cap,r,x,e.top,e.score⟩ e.data
  a.row + leftBill a o t l fuel cells +
    match hitL o t l fuel cells e.pops with
    | none => 0
    | some z => rightBill a o t u fuel z.data

theorem row_paid {Q} (a : Tariff) (o : Ops Q) {x t l u fuel e f}
    (h : advance o x t l u fuel e = some f) :
    rowBill a o x t l u fuel e + e.pops*a.drop = a.row + 2*a.keep + f.pops*a.drop := by
  let r := e.cap + (u-e.top)/(t-x)
  let cells := o.pushR ⟨e.cap,r,x,e.top,e.score⟩ e.data
  cases hg : hitL o t l fuel cells e.pops with
  | none => simp only [cells,r] at hg
            simp [advance,hg] at h
  | some v =>
    have L := left_paid a o hg
    cases hj : hitR o t u fuel v.data v.drops with
    | none =>
      simp only [cells,r] at hg
      simp [advance,hg,hj] at h
    | some z =>
      have R := right_paid a o hj
      simp only [cells,r] at hg
      simp [advance,hg,hj] at h
      subst f
      simp only [rowBill,hg]
      simp only [cells,r] at L
      omega

def bill {Q} (a : Tariff) (o : Ops Q) (r b q : Path) (B z : ℝ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    bill a o r b q B z i +
      match feed o r b q B z i with
      | none => 0
      | some w => rowBill a o (1/w.prod^2) (1/(w.prod*r i)^2)
          (w.sum+b i) (w.sum+b i+B) (2*(i+1)+1) w.live

theorem bill_exact {Q} (a : Tariff) (o : Ops Q) {r b q B z n w}
    (h : feed o r b q B z n = some w) :
    bill a o r b q B z n = n*(a.row+2*a.keep)+w.live.pops*a.drop := by
  induction n generalizing w with
  | zero =>
    simp only [feed,Option.some.injEq] at h
    subst w
    simp [bill]
  | succ i ih =>
    cases g : feed o r b q B z i with
    | none => simp [feed,g] at h
    | some c =>
      cases f : advance o (1/c.prod^2) (1/(c.prod*r i)^2)
          (c.sum+b i) (c.sum+b i+B) (2*(i+1)+1) c.live with
      | none => simp [feed,g,f,-one_div] at h
      | some e =>
        have row := row_paid a o f
        simp [feed,g,f,-one_div] at h
        subst w
        simp only [bill,g,ih g]
        rw [Nat.succ_mul i (a.row+2*a.keep)]
        omega

theorem linear_work {Q} (a : Tariff) (o : Ops Q) (r b q : Path) (B z : ℝ) (n : ℕ)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) (hb : ∀ i < n, 0 ≤ b i) (hB : 0 ≤ B) :
    ∀ m ≤ n, bill a o r b q B z m ≤ m*(a.row+2*a.keep+2*a.drop) := by
  intro m hm
  by_cases h : m = 0
  · subst m; simp [bill]
  obtain ⟨v,f,g,_⟩ := feed_minima o r b q B z n hr hb hB m (by omega) hm
  rw [bill_exact a o f, mul_add m (a.row+2*a.keep),← mul_assoc m 2,mul_comm m 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

/-- The three columns are prices outside the sweeps, for a discarded cell,
and for a retained cell, respectively. See the accounting in Scope.md. -/
theorem operation_table {Q} (o : Ops Q) (r b q : Path) (B z : ℝ) (n : ℕ)
    (hr : ∀ i < n, 0 < r i ∧ r i < 1) (hb : ∀ i < n, 0 ≤ b i) (hB : 0 ≤ B) :
    bill ⟨15,3,9⟩ o r b q B z n ≤ 39*n ∧
    bill ⟨1,1,1⟩ o r b q B z n ≤ 5*n ∧
    bill ⟨0,0,1⟩ o r b q B z n ≤ 2*n ∧
    bill ⟨2,1,2⟩ o r b q B z n ≤ 8*n := by
  have h (a : Tariff) := linear_work a o r b q B z n hr hb hB n le_rfl
  exact ⟨by rw [mul_comm 39]; exact h ⟨15,3,9⟩,
    by rw [mul_comm 5]; exact h ⟨1,1,1⟩,
    by rw [mul_comm 2]; exact h ⟨0,0,1⟩,
    by rw [mul_comm 8]; exact h ⟨2,1,2⟩⟩
#print axioms left_paid
#print axioms right_paid
#print axioms row_paid
#print axioms bill_exact
#print axioms linear_work
#print axioms operation_table
end
end Periodic.Corridor
