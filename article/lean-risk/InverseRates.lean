import EvenDepth
namespace Periodic.InverseRates
noncomputable section
set_option maxHeartbeats 2300000

/-- A pair contains r and r+2. A singleton contains r+2. -/
structure Block where
  r : ℕ
  pair : Bool

def size : List Block → ℕ
  | [] => 0
  | a :: l => size l + if a.pair then 2 else 1

def gap (k : ℕ) := 4*k+23
def speed (a : Block) (k : ℕ) := if a.pair then 4*gap k+23 else gap k+1

def rate : List Block → ℕ
  | [] => 8
  | a :: l => speed a (rate l)

def line : List Block → ℕ → ℤ
  | [], i => -8*(i:ℤ)
  | a :: l, i => line l (a.r+1)+(gap (rate l):ℤ)+
      (speed a (rate l):ℤ)*((a.r:ℤ)-i)

theorem growth (a : Block) (l : List Block) :
    rate l < rate (a :: l) ∧ gap (rate l) + 1 ≤ rate (a :: l) ∧
    rate (a :: l) ≤ 7*gap (rate l) := by
  simp only [rate,speed,gap]
  split <;> omega

theorem lower (l : List Block) : 8 ≤ rate l := by
  induction l with
  | nil => exact le_rfl
  | cons a l h => exact h.trans (growth a l).1.le

theorem upper (l : List Block) : rate l + 8 ≤ 16*4^size l := by
  induction l with
  | nil => simp [rate,size]
  | cons a l ih =>
    simp only [size,rate,speed,gap]
    split <;> rw [pow_add] <;> norm_num <;> omega

theorem slope (l : List Block) (i j : ℕ) :
    line l i-line l j=(rate l:ℤ)*((j:ℤ)-i) := by
  cases l <;> simp only [line,rate] <;> push_cast <;> ring

theorem anchor (a : Block) (l : List Block) :
    line (a::l) a.r = line l (a.r+1) + gap (rate l) := by simp [line]

theorem left (a : Block) (l : List Block) (i : ℕ) (h : i ≤ a.r) :
    line l i + 47 ≤ line (a::l) i := by
  have inc : (rate l:ℤ) ≤ rate (a::l) := by exact_mod_cast (growth a l).1.le
  have q := mul_le_mul_of_nonneg_right inc (show 0 ≤ (a.r:ℤ)-i by omega)
  have s := slope l i (a.r+1)
  push_cast at s
  have t := anchor a l
  unfold gap at t
  push_cast at t
  have hl : (8:ℤ) ≤ rate l := by exact_mod_cast lower l
  linarith only [s,t,q,hl,slope (a::l) i a.r]

theorem right (a : Block) (l : List Block) (i : ℕ) (h : a.r < i) :
    line (a::l) i + 1 ≤ line l i := by
  have inc : (rate l:ℤ) ≤ rate (a::l) := by exact_mod_cast (growth a l).1.le
  have q := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ (i:ℤ)-a.r by omega) (sub_nonneg.mpr inc)
  have s := slope l (a.r+1) i
  push_cast at s
  have t : (gap (rate l):ℤ) + 1 ≤ rate (a::l) := by exact_mod_cast (growth a l).2.1
  linarith only [s,t,q,anchor a l,slope (a::l) a.r i]

#print axioms growth
#print axioms lower
#print axioms upper
#print axioms slope
#print axioms anchor
#print axioms left
#print axioms right
end
end Periodic.InverseRates
