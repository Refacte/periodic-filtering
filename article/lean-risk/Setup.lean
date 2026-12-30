import Regularity
import Area

namespace Periodic.Setup
noncomputable section
open Grid Bank

def α : ℝ := 1/131072
def m : ℕ := 131072
def L : ℝ := 19660800 * 512^2
def M : ℝ := 3072 / α^4 + 1680 * ((m:ℝ)+1)^5
def reg (b : Bool) (k j : ℕ) : Prop := b = false ∨ j + m < 5*k
instance (b : Bool) (k j : ℕ) : Decidable (reg b k j) := by unfold reg; infer_instance

def w (b : Bool) (k : ℕ) (x : ℝ) : ℝ :=
  if b then 1 - Taper.cut ((x-4*k)/k) else 1

def dw (b : Bool) (k : ℕ) (x : ℝ) : ℝ :=
  let z := Taper.level ((x-4*k)/k)
  if b then -(140*z^3*(1-z)^3)/k else 0

def wt (b : Bool) (k : ℕ) (j : ℕ) := w b k j
def u (b : Bool) (k : ℕ) (j : ℕ) : ℝ :=
  if b then 1 / ((min k (5*k-j) : ℕ) : ℝ) else 1 / (k:ℝ)

variable {ι : Type*}
def slow (s : Finset ι) (l : ι → ℝ) := s.filter fun i => l i ≤ α
def fast (s : Finset ι) (l : ι → ℝ) := s.filter fun i => α < l i

def prof (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k : ℕ) (x : ℝ) :=
  w b k x * Hat.profile s a l x
def A (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k j : ℕ) :=
  prof s a l b k j
def T (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k j : ℕ) :=
  Variance.T s a l (wt b k) (u b k) j
def DA (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k : ℕ) (x : ℝ) :=
  ∑ i ∈ s, (dw b k x - w b k x * l i) * (a i * Real.exp (-(l i*x)))
def v (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k j : ℕ) :=
  DA s a l b k j / A s a l b k j
def H (s : Finset ι) (a l : ι → ℝ) (k : ℕ) :=
  105*((m:ℝ)+1)^4 * total s a l / (k:ℝ)^4
def G (s : Finset ι) (a l : ι → ℝ) (j : ℕ) :=
  Hat.profile (fast s l) a l j
def band (b : Bool) (k j : ℕ) : Prop := b = true ∧ 5*k ≤ j+m+1 ∧ j < 5*k
instance (b : Bool) (k j : ℕ) : Decidable (band b k j) := by unfold band; infer_instance
def terminal (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k j : ℕ) :=
  if band b k j then H s a l k else 0
def extra (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k j : ℕ) :=
  8 * G s a l j + 16 * terminal s a l b k j
def r (s : Finset ι) (a l : ι → ℝ) (b : Bool) (k j : ℕ) :=
  L * Variance.loss (slow s l) a l (wt b k) (u b k) j + extra s a l b k j
end
end Periodic.Setup
