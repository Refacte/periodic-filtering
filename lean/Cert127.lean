import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Filter127.Cert
abbrev Row := Int × Nat × Int × Int
def cells (z : Nat) : Nat → Nat → List Row → Bool
  | a, b, [] => a == 0 && b == 0
  | a, b, (c,q,l,h)::xs =>
    decide (l ≤ h) && decide (c = (1000000 : Int)*a - 2000*z*b + (z:Int)*z*q) &&
    (if xs.isEmpty then decide (0 < c) else true) && cells z b q xs
def square : List Row → Int
  | [] => 0
  | (c,_,_,_)::xs => c*c + square xs
def top : List Row → Int
  | [] => 0
  | (c,_,l,h)::xs => max (c*l) (c*h) + top xs
def check (z : Nat) (xs : List Row) : Bool :=
  cells z 0 0 xs && decide (top xs < 0) &&
  decide ((100000 : Int)^2 * top xs * top xs >
    (100008 : Int)^2 * (1000000000 : Int)^2 * square xs)

def eval (x : ℝ) : List Row → ℝ
  | [] => 0
  | (c,_,_,_)::xs => c + x * eval x xs
def quo (x : ℝ) : List Row → ℝ
  | [] => 0
  | (_,q,_,_)::xs => q + x * quo x xs

theorem identity (x : ℝ) (z : Nat) (xs : List Row) (a b : Nat)
    (hc : cells z a b xs = true) :
    eval x xs = (1000*x-z)^2 * quo x xs + 1000000*a + (1000000*x-2000*z)*b := by
  induction xs generalizing a b with
  | nil =>
    simp [cells] at hc
    simp [hc.1,hc.2,eval,quo]
  | cons r xs ih =>
    rcases r with ⟨c,q,l,h⟩
    simp only [cells, Bool.and_eq_true, decide_eq_true_eq] at hc
    have he : (c : ℝ) = 1000000*a - 2000*z*b + (z:ℝ)*z*q := by
      exact_mod_cast hc.1.1.2
    rw [eval,quo,ih b q hc.2,he]
    ring

theorem quo_nonneg (x : ℝ) (hx : 0 ≤ x) (xs : List Row) :
    0 ≤ quo x xs := by
  induction xs with
  | nil => exact le_rfl
  | cons r xs ih =>
    rcases r with ⟨c,q,l,h⟩
    rw [quo]
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg hx ih)

theorem polynomial (z : Nat) (xs : List Row) (h : check z xs = true)
    (x : ℝ) (hx : 0 ≤ x) : 0 ≤ eval x xs := by
  simp only [check,Bool.and_eq_true] at h
  rw [identity x z xs 0 0 h.1.1]
  simpa using mul_nonneg (sq_nonneg (1000*x-z)) (quo_nonneg x hx xs)

def Fits : List Row → List ℝ → Prop
  | [], [] => True
  | (c,_,l,h)::xs, v::vs => (c = 0 ∨ (l ≤ 1000000000*v ∧ 1000000000*v ≤ h)) ∧ Fits xs vs
  | _, _ => False
def dot : List Row → List ℝ → ℝ
  | (c,_,_,_)::xs, v::vs => c*v + dot xs vs
  | _, _ => 0
def ss : List Row → ℝ
  | [] => 0
  | (c,_,_,_)::xs => (c:ℝ)^2 + ss xs

theorem bound (xs : List Row) (vs : List ℝ) (hf : Fits xs vs) :
    1000000000 * dot xs vs ≤ (top xs:ℝ) := by
  induction xs generalizing vs with
  | nil => cases vs <;> simp [dot,top]
  | cons r xs ih =>
    rcases r with ⟨c,q,l,h⟩
    cases vs with
    | nil => exact False.elim hf
    | cons v vs =>
      rw [Fits] at hf
      have hs := ih vs hf.2
      have hh : 1000000000 * (c*v) ≤ ((max (c*l) (c*h):Int):ℝ) := by
        rw [Int.cast_max,Int.cast_mul,Int.cast_mul]
        rcases hf.1 with h0 | hv
        · simp [h0]
        rcases le_total 0 (c:ℝ) with p | p
        · apply le_trans _ (le_max_right _ _)
          nlinarith [mul_le_mul_of_nonneg_left hv.2 p]
        · apply le_trans _ (le_max_left _ _)
          nlinarith [mul_le_mul_of_nonpos_left hv.1 p]
      rw [dot,top, Int.cast_add,mul_add]
      exact add_le_add hh hs

theorem sized (xs : List Row) : ss xs = (square xs:ℝ) ∧ 0 ≤ ss xs := by
  induction xs with
  | nil => simp [ss,square]
  | cons r xs ih =>
    rcases r with ⟨c,q,l,h⟩
    rw [ss,square]
    exact ⟨by rw [Int.cast_add, Int.cast_mul, ih.1,pow_two],add_nonneg (sq_nonneg _) ih.2⟩

theorem strict_gap (z : Nat) (xs : List Row) (h : check z xs = true)
    (vs : List ℝ) (hf : Fits xs vs) (s : ℝ) (hs : s^2 = ss xs) :
    dot xs vs < -(100008/100000)*s := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hn : (top xs:ℝ) < 0 := by exact_mod_cast h.1.2
  have he : (100000:ℝ)^2 * top xs * top xs >
      (100008:ℝ)^2 * (1000000000:ℝ)^2 * (square xs:ℝ) := by exact_mod_cast h.2
  rw [← (sized xs).1, ← hs] at he
  by_contra! hc
  have le : -(100000*(top xs:ℝ)) ≤ 100008*1000000000*s := by
    linarith [bound xs vs hf]
  nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ -(100000*(top xs:ℝ))) le]

#print axioms identity
#print axioms quo_nonneg
#print axioms polynomial
#print axioms bound
#print axioms sized
#print axioms strict_gap

def endpoint : List Row → Int
  | [] => 0
  | (c,_,_,_)::xs => if xs.isEmpty then c else endpoint xs

theorem last_pos (z : Nat) (xs : List Row) (a b : Nat)
    (hc : cells z a b xs = true) (hn : xs ≠ []) : 0 < endpoint xs := by
  induction xs generalizing a b with
  | nil => contradiction
  | cons r xs ih =>
    rcases r with ⟨c,q,l,h⟩
    simp only [cells,Bool.and_eq_true] at hc
    rw [endpoint]
    split
    · rename_i he
      have h' := hc.1.2
      simpa [he] using h'
    · rename_i he
      apply ih b q hc.2
      exact fun eq => he (by simp [eq])

theorem positive (z : Nat) (xs : List Row) (h : check z xs = true)
    (vs : List ℝ) (hf : Fits xs vs) (s y mass err : ℝ)
    (hs : s^2 = ss xs) (hp : 0 ≤ s) (hm : 0 ≤ mass)
    (he : -s ≤ err) (ho : dot xs vs + (endpoint xs:ℝ)*y = mass + err) :
    0 < y := by
  have hg := strict_gap z xs h vs hf s hs
  simp only [check,Bool.and_eq_true] at h
  have hn : xs ≠ [] := by
    intro hh
    subst xs
    simp [top] at h
  have hw : (0:ℝ) < endpoint xs := by exact_mod_cast last_pos z xs 0 0 h.1.1 hn
  by_contra! hy
  linarith [mul_nonpos_of_nonneg_of_nonpos hw.le hy]

#print axioms last_pos
#print axioms positive
end Filter127.Cert
