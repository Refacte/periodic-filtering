import InverseSite
namespace Periodic.InverseDepth
noncomputable section
open InverseSite
set_option maxHeartbeats 1800000

/-- Moments are normalized by the moment of the target cell.
The local analytic assumptions hold only when the entering sum is small. -/
structure Arc (z X e t x y r : ℝ) (L : ℕ) : Prop where
  power : X^4 ≤ 625*z
  enter : e^4 ≤ 16*z
  sign : 0 ≤ e
  next : X ≤ 0.0021 → 0.827 < t
  loss : x < 0 → ∃ v p : ℝ, -x ≤ v*p ∧ 0 ≤ v ∧ v^2 ≤ z ∧ p ≤ 256*(L:ℝ)^2
  first : 0.827 < t → t^2*r ≤ y
  terminal : 0.827 < t → (1-e)*y ≤ e*(1-x)

theorem depth {d L : ℕ} (hd : 8 ≤ d) (hl : L ≤ 7*d)
    {q w h r : ℝ} (hq : q ≤ 4*bit (4*d+23)) (hr : bit d / 4 ≤ r)
    (front : q ≤ 1/2400 → w ≤ 16*q)
    (arc : w+h ≤ bit d ^4/2^16 → ∃ X e t x y : ℝ, Arc (w+h) X e t x y r L) :
    bit (4*d+17) < h := by
  have u := scales hd hl
  have j := incoming hd hq
  have v : bit (4*d+17) = bit d ^4 / 2^17 := by
    rw [bit,bit,pow_add,mul_comm 4 d,pow_mul]
    ring
  rw [v]
  refine EvenDepth.positive u.1 j.1 (front j.2) ?_ u.2.1
  intro hz
  obtain ⟨X,e,t,x,y,b⟩ := arc hz
  obtain ⟨hx,he⟩ := small hd hz b.power b.enter
  have ht := b.next hx
  refine ⟨t,e,x,y,r,ht,b.sign,he,?_,hr,b.first ht,b.terminal ht⟩
  by_cases g : x < 0
  · obtain ⟨w',p,f,a,c,k⟩ := b.loss g
    apply height hd hl f a _ k
    by_contra! hs
    have n := pow_lt_pow_left₀ hs (by positivity) (by decide : (2:ℕ) ≠ 0)
    linarith only [n,c,hz]
  · linarith

theorem anti {i j : ℕ} (h : i ≤ j) : bit j ≤ bit i := by
  unfold bit
  gcongr
  norm_num

#print axioms depth
#print axioms anti
end
end Periodic.InverseDepth
