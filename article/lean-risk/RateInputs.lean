import RateFloor
namespace Periodic.RateInputs
noncomputable section
open RateBase RateLog RateTransfer Real
set_option maxHeartbeats 2500000

variable {L a r d Z : ℝ}

theorem bitsPower (h : 0 < L) (m : ℕ) : dy (↑m*bits L) = L^m := by
  rw [← RateTransfer.pow]
  have f : dy (bits L) = L := rpow_logb (by norm_num) (by norm_num) h
  rw [f]

theorem first (h : 0 < L) (hr : r ≤ 160*L^2*dy (-L)) :
    r ≤ dy (-L+2*bits L+15) := by
  have u := bitsPower h 2
  have v := RateTransfer.nat 15
  norm_num at u v
  rw [add,add,u,v]
  linarith only [hr,show 0 ≤ L^2*dy (-L) from mul_nonneg (sq_nonneg _) (pos _).le]

theorem cap (h : 0 < L) (hd : d ≤ (96*L^2)^4 *dy (-4*a)) :
    d ≤ dy (-4*a+8*bits L+48) := by
  have u := bitsPower h 8
  have v := RateTransfer.nat 48
  norm_num at u v
  rw [add,add,u,v]
  have hp := mul_nonneg (show 0 ≤ L^8 by positivity) (pos (-4*a)).le
  rw [mul_pow,← pow_mul,show 2*4=8 by decide] at hd
  linarith only [hd,hp]

theorem lower (h : 0 < L) (hz : dy (-4*a-48)/L^8 ≤ Z) :
    dy (-4*a-8*bits L-48) ≤ Z := by
  rw [show -4*a-8*bits L-48 = (-4*a-48)+(-(↑(8:ℕ)*bits L)) by push_cast;ring,add]
  rw [show dy (-(↑(8:ℕ)*bits L)) = (dy (↑(8:ℕ)*bits L))⁻¹ from
    rpow_neg (by norm_num) _,bitsPower h,← div_eq_mul_inv]
  exact hz

/-- These are the explicit inequalities on the stationary data before
any logarithmic allowance is introduced. -/
structure Local (M : ℝ) (n : ℕ) (X Y d e : ℕ → ℝ) : Prop where
  start : X n ≤ 160*level M n^2*dy (-level M n)
  enter : ∀ k < n, X k ^4 ≤ 625*(Y (k+1)+e (k+1))
  inner : ∀ k ≤ n, Y k ^4 ≤ 625*(X k+d k)
  de : ∀ k < n, e (k+1) ≤ (96*level M k^2)^4 *dy (-4*level M k)
  dd : ∀ k ≤ n, d k ≤ (96*level M k^2)^4 *dy (-4*shift M k)
  left : ∀ k ≤ n, dy (-4*shift M k-48)/level M k^8 ≤ X k+d k
  right : ∀ k ≤ n, dy (-4*after M k-48)/level M k^8 ≤ Y k+e k

theorem data {M : ℝ} {n : ℕ} {X Y d e : ℕ → ℝ} (h : 4096 ≤ M)
    (c : Local M n X Y d e) : RateBlock.Data M n X Y d e := by
  have p (k : ℕ) : 0 < level M k := by linarith only [RateBase.floor h k]
  exact ⟨first (p n) c.start,c.enter,c.inner,fun k g => cap (p k) (c.de k g),
    fun k g => cap (p k) (c.dd k g),fun k g => lower (p k) (c.left k g),
    fun k g => lower (p k) (c.right k g)⟩

def Family (M B C D : ℝ) := ∀ n : ℕ, 2*((n:ℝ)+1) ≤ B →
    ∃ X Y d e, Local M n X Y d e ∧
      ((∀ k ≤ n, D < d k ∧ D < e k) → 2*((n:ℝ)+1) ≤ C)

theorem convert {M B C D : ℝ} (h : 4096 ≤ M) (s : Family M B C D) :
    RateFloor.Blocks M B C D := by
  intro n hn
  obtain ⟨X,Y,d,e,c,g⟩ := s n hn
  exact ⟨X,Y,d,e,data h c,g⟩

theorem both {B C D : ℝ} (hp : 0 < D) (hu : D ≤ 1/2) (hc : 0 ≤ C) :
    (Family (2^20) B C D → min B (RateWidth.width D)-11 < C) ∧
    (Family (2^12) B C D → min B (RateWidth.width D)-7 < C) :=
  ⟨fun a => RateFloor.eleven hp hu hc (convert (by norm_num) a),
    fun a => RateFloor.seven hp hu hc (convert (by norm_num) a)⟩

#print axioms bitsPower
#print axioms first
#print axioms cap
#print axioms lower
#print axioms data
#print axioms convert
#print axioms both
end
end Periodic.RateInputs
