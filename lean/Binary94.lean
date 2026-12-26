import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section
namespace Filter94.Binary94
open Finset
set_option maxHeartbeats 1200000

/- Reduction at 2, including a denominator witness. -/
def red (q : ℚ) (v : ZMod 2) : Prop :=
  ∃ a b : ℤ, (b : ZMod 2) = 1 ∧ (a : ZMod 2) = v ∧ q * b = a

theorem redInt (a : ℤ) : red a a := ⟨a,1,by simp,rfl,by simp⟩

theorem redMul {x y : ℚ} {r s : ZMod 2} (h : red x r) (k : red y s) :
    red (x*y) (r*s) := by
  obtain ⟨a,b,hb,ha,hx⟩ := h
  obtain ⟨c,d,hd,hc,hy⟩ := k
  refine ⟨a*c,b*d,by simp [hb,hd],by simp [ha,hc],?_⟩
  push_cast
  rw [← hx, ← hy]; ring

theorem redAdd {x y : ℚ} {r s : ZMod 2} (h : red x r) (k : red y s) :
    red (x+y) (r+s) := by
  obtain ⟨a,b,hb,ha,hx⟩ := h
  obtain ⟨c,d,hd,hc,hy⟩ := k
  refine ⟨a*d+b*c,b*d,by simp [hb,hd],by simp [ha,hc,hb,hd],?_⟩
  push_cast
  rw [← hx, ← hy]; ring

theorem redSum (s : Finset ℕ) (x : ℕ → ℚ) (v : ℕ → ZMod 2)
    (h : ∀ j ∈ s, red (x j) (v j)) : red (∑ j ∈ s, x j) (∑ j ∈ s, v j) := by
  induction s using Finset.induction_on with
  | empty => simpa using redInt 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact redAdd (h a (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem cancelOdd {x : ℚ} (k : ℤ) (hk : (k : ZMod 2) = 1) (h : red (k*x) 1) :
    red x 1 := by
  obtain ⟨a,b,hb,ha,hx⟩ := h
  refine ⟨a,k*b,by simp [hk,hb],ha,?_⟩
  rw [Int.cast_mul, ← hx]; ring

theorem nonzero {x : ℚ} (h : red x 1) : x ≠ 0 := by
  obtain ⟨a,b,_,ha,hx⟩ := h
  rintro rfl
  rw [zero_mul] at hx
  have h : a = 0 := by exact_mod_cast hx.symm
  simp [h] at ha

theorem oddRow (m : ℕ) (hm : 0 < m) :
    (∑ j ∈ range m, (m.choose j : ZMod 2)) = 1 := by
  have h := congrArg (fun a : ℕ => (a : ZMod 2)) (Nat.sum_range_choose m)
  simp only [sum_range_succ, Nat.choose_self] at h
  push_cast at h
  rw [show (2:ZMod 2) = 0 by decide, zero_pow hm.ne'] at h
  exact (eq_neg_of_add_eq_zero_left h).trans (by decide)

def u (n : ℕ) : ℤ := (-1)^n - 2^n
def w (n : ℕ) : ℤ := (-1)^n + 2^n
def den (m : ℕ) : ℤ := 2^m + (-1)^(m+1)

theorem reduceFactors {n : ℕ} (hn : 0 < n) :
    ((u n : ZMod 2) = 1) ∧ ((w n : ZMod 2) = 1) ∧ ((den n : ZMod 2) = 1) := by
  simp only [u,w,den]
  push_cast
  simp [show (2:ZMod 2) = 0 by decide, zero_pow hn.ne', show (-1:ZMod 2) = 1 by decide]

def conv (m : ℕ) (A X : ℕ → ℚ) : ℚ :=
  ∑ j ∈ range m, (m.choose j:ℚ) * A (j+1) * X (m-j)

theorem reduceConv {m : ℕ} (hm : 0 < m) (A X : ℕ → ℚ)
    (h : ∀ k, 0 < k → k ≤ m → red (A k) 1 ∧ red (X k) 1) :
    red (conv m A X) 1 := by
  rw [← oddRow m hm]
  refine redSum _ _ _ ?_
  intro j hj
  have hj' := mem_range.mp hj
  have rc := redInt (m.choose j)
  push_cast at rc
  simpa using redMul (redMul rc (h (j+1) (by omega) (by omega)).1)
    (h (m-j) (by omega) (by omega)).2

/- A_n = 8^(n-1) n! [t^n] a, X_n = 8^(n-1) n! [t^n] exp a.
   The two recurrences follow from differentiating the exponentials. -/
theorem units (A X : ℕ → ℚ) (a : A 1 = 1) (x : X 1 = 1)
    (ha : ∀ m, 0 < m → (den m:ℚ) * A (m+1) =
      3 * conv m (fun k => u k * A k) (fun k => w k * A k))
    (hx : ∀ m, 0 < m → X (m+1) = A (m+1) + 8 * conv m A X)
    (n : ℕ) (hn : 0 < n) : red (A n) 1 ∧ red (X n) 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ m =>
      by_cases hm : m = 0
      · subst m
        simp only [Nat.zero_add,a,x]
        constructor <;> simpa using redInt 1
      have h := reduceConv (m := m) (by omega) A X
        (fun k hk kl => ih k (by omega) hk)
      have g : red (A (m+1)) 1 := by
        apply cancelOdd (den m) (reduceFactors (by omega : 0 < m)).2.2
        rw [ha m (by omega)]
        have hl : red 3 1 := by
          convert redInt 3 using 1
        rw [← one_mul (1:ZMod 2)]
        apply redMul hl
        apply reduceConv (by omega)
        intro k hk kl
        have r := (ih k (by omega) hk).1
        exact ⟨by simpa [(reduceFactors hk).1] using redMul (redInt (u k)) r,
          by simpa [(reduceFactors hk).2.1] using redMul (redInt (w k)) r⟩
      refine ⟨g,?_⟩
      rw [hx m (by omega)]
      have h8 : red 8 0 := by
        convert redInt 8 using 1
      simpa using redAdd g (redMul h8 h)

theorem noMissingPower (A X : ℕ → ℚ) (a : A 1 = 1) (x : X 1 = 1)
    (ha : ∀ m, 0 < m → (den m:ℚ) * A (m+1) =
      3 * conv m (fun k => u k * A k) (fun k => w k * A k))
    (hx : ∀ m, 0 < m → X (m+1) = A (m+1) + 8 * conv m A X)
    (n : ℕ) (hn : 0 < n) : X n ≠ 0 :=
  nonzero (units A X a x ha hx n hn).2

#print axioms redInt
#print axioms redMul
#print axioms redAdd
#print axioms redSum
#print axioms cancelOdd
#print axioms nonzero
#print axioms oddRow
#print axioms reduceFactors
#print axioms reduceConv
#print axioms units
#print axioms noMissingPower

end Filter94.Binary94
end
