import LogScale

namespace Periodic.ScaleJoin
noncomputable section
set_option maxHeartbeats 2000000

/-- A binding even tap after a nonpositive left endpoint is impossible.
If the right endpoint exceeds the hat mass, the Green bound on that
cell gives full positivity. At the last cell use the terminal bound. -/
theorem slack {x z y M d g : ℝ} (hx : x ≤ 0) (hz : 0 < z)
    (hd : 0 ≤ d) (bind : 0 < d → y = M+2*z-x)
    (green : M < y → g = 1) (right : y ≤ M ∨ g+d ≤ 1) :
    d = 0 := by
  by_contra h
  have p := lt_of_le_of_ne hd (Ne.symm h)
  have a : M < y := by linarith [bind p]
  rcases right with b|b
  · exact (not_lt.mpr b) a
  · linarith [green a]

/-- Scalar data from two cells starting at an odd nonpositive height.
R is half the density at the even join. The lower and upper Green
bounds on the consecutive cells use the same R. -/
def Pair (x y w v R : ℝ) : Prop :=
  ∃ (z e d M a t g : ℝ),
    0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1/2 ∧
    e^2 = 1-w-d ∧ (2*e-e^2)+a = 1+2*d ∧ v = g+d ∧
    e*(1-e)*R ≤ e*x+(1-e)*z ∧
    (0 < d → y = M+2*z-x) ∧
    (0 < z → M < y → g = 1) ∧ (y ≤ M ∨ g+d ≤ 1) ∧
    (0 < z → a < 1 → 0 < t ∧ t ≤ a ∧
      (1-t)*z+t*y ≤ t*(1-t)*R ∧ (y < 0 → g = t^2))

theorem propagate {x y w v R : ℝ} (hx : x ≤ 0) (hw : 0 < w ∧ w ≤ 1/4)
    (hR : 0 < R) (pair : Pair x y w v R) :
    y < -R ∧ (0 < v ∧ v ≤ 1/4) := by
  rcases pair with ⟨z,e,d,M,a,t,g,he,he1,hd,hd1,odd,even,last,left,bind,green,right,root⟩
  have hepos : 0 < e := by
    by_contra! h
    have j : e = 0 := by linarith
    rw [j] at odd
    linarith [hw.2]
  have hen : 0 < 1-e := by
    by_contra! h
    have j : e = 1 := by linarith
    rw [j] at odd
    linarith [hw.1]
  have lower : e*R ≤ z := by
    apply le_of_mul_le_mul_left _ hen
    linarith only [left,mul_nonpos_of_nonneg_of_nonpos he hx]
  have hz := lt_of_lt_of_le (mul_pos hepos hR) lower
  have dzero := slack hx hz hd bind (green hz) right
  have big : 4/5 ≤ e := by
    by_contra! h
    nlinarith only [mul_nonneg he (sub_nonneg.mpr h.le),odd,hw.2,dzero,h]
  have bound : a ≤ 1/20 := by
    nlinarith only [even,dzero,mul_nonneg (sub_nonneg.mpr big) hen.le,big]
  obtain ⟨ht,hta,upper,out⟩ := root hz (by linarith)
  have small : t ≤ 1/20 := hta.trans bound
  have up : y < -R := by
    have k : z-t*R ≥ 3/4*R := by
      linarith only [lower,mul_le_mul_of_nonneg_right big hR.le,
        mul_le_mul_of_nonneg_right small hR.le]
    have m := mul_le_mul (by linarith : (9:ℝ)/10 ≤ 1-t) k (by positivity) (by linarith)
    apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [upper,m,hR,mul_le_mul_of_nonneg_right small hR.le]
  rw [last,out (by linarith),dzero,add_zero]
  exact ⟨up,by positivity,by nlinarith only [small,mul_nonneg ht.le (sub_nonneg.mpr small)]⟩

/-- Induction on the number of odd-to-odd pairs. -/
theorem join_positive (x w R : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    (hR : ∀ i, i < N → 0 < R i) (hw : 0 < w 0 ∧ w 0 ≤ 1/4)
    (terminal : -R (N-1) ≤ x N)
    (data : ∀ i, i < N → x i ≤ 0 → Pair (x i) (x (i+1)) (w i) (w (i+1)) (R i)) :
    0 < x 0 := by
  by_contra! initial
  have step (i : ℕ) (hi : i < N) : x (i+1) < -R i ∧ (0 < w (i+1) ∧ w (i+1) ≤ 1/4) := by
    induction i with
    | zero => exact propagate initial hw (hR 0 hi) (data 0 hi initial)
    | succ i ih =>
      have p := ih (by omega)
      have f : x (i+1) ≤ 0 := by linarith [p.1,hR i (by omega)]
      exact propagate f p.2 (hR _ hi) (data _ hi f)
  have endpt := (step (N-1) (by omega)).1
  rw [Nat.sub_add_cancel hN] at endpt
  exact (not_lt.mpr terminal) endpt

/-- An upper bound with only the first even constraint retained.
The two clauses for the first cell follow from a crossing there. -/
theorem height {x z y m M A g a d w : ℝ}
    (hw : 0 < w ∧ w ≤ 1/4) (hd : 0 ≤ d ∧ d ≤ 1/2)
    (odd : A = 1-w-d) (even : g+a = 1+2*d)
    (root : 0 < A → A < 1 → g < 1 ∧ (0 ≤ z → x ≤ m))
    (signs : z < 0 → y ≤ 0 → a = 0)
    (mass : M ≤ 2*m) (hm : 0 ≤ m) (tap : x+y ≤ M+2*z) :
    x ≤ 2*m := by
  have k := root (by linarith [hw.2,hd.2]) (by linarith [hw.1,hd.1])
  rcases le_or_gt 0 z with p|p
  · linarith [k.2 p]
  · by_cases t : y ≤ 0
    · linarith [signs p t,k.1,hd.1]
    · linarith

theorem height_distance {x y m : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h1 : x ≤ 2*m) (h2 : y ≤ 2*m) : |x-y| ≤ 2*m := by
  rw [abs_le]
  constructor <;> linarith

/-- Consecutive moment quotients and the two alternatives for the join.
m is m_b, n is m_{b+1}, K is m_k, q is q_h. -/
theorem shift {q m n j K a b B : ℝ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hK : 0 ≤ K)
    (hB : 1 ≤ B) (inbound : q ≤ a) (step : a*m = n)
    (cases : n = K ∨ (1 ≤ B*b ∧ b*n = j ∧ b*j ≤ K)) :
    q*m ≤ B^2*K := by
  have u : q*m ≤ n := (mul_le_mul_of_nonneg_right inbound hm).trans_eq step
  apply u.trans
  rcases cases with h|⟨lb,f,g⟩
  · rw [h]
    exact le_mul_of_one_le_left hK (by nlinarith)
  · have hb : 0 ≤ b := by
      by_contra! neg
      linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ B) neg.le]
    have hj : 0 ≤ j := f ▸ mul_nonneg hb hn
    have h1 : n ≤ B*j := by
      rw [← f]
      linarith only [mul_le_mul_of_nonneg_right lb hn]
    have h2 : j ≤ B*K := by
      linarith only [mul_le_mul_of_nonneg_right lb hj, mul_le_mul_of_nonneg_left g (by linarith : 0 ≤ B)]
    linarith only [h1,mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ B)]

theorem target {τ K L P Q : ℝ}
    (hK : 0 ≤ K) (m : Q*K = L) (drop : τ ≤ 12*Q)
    (density : 2*L ≤ P) : τ*K ≤ 6*P := by
  linarith only [density,m,mul_le_mul_of_nonneg_right drop hK]

/-- Cancellation on the common suffix, without a factor in the tail length. -/
theorem cancel {E w v x z q m K P B ρ τ : ℝ}
    (hu : 0 < τ) (hr : 0 ≤ ρ) (hq : 0 ≤ q)
    (hx : 0 < x ∧ x ≤ 2*m) (hz : 0 < z ∧ z ≤ 2*m)
    (loss : |w-v| ≤ 6*q*ρ) (step : q*m ≤ B^2*K)
    (drop : τ*K ≤ 6*P) (energy : E ≤ |w-v| * |x-z|) :
    τ*E ≤ 72*B^2*ρ*P := by
  have xy := height_distance hx.1 hz.1 hx.2 hz.2
  have j := energy.trans (mul_le_mul loss xy (abs_nonneg _) (by positivity))
  calc
    τ*E ≤ τ*(6*q*ρ*(2*m)) := mul_le_mul_of_nonneg_left j hu.le
    _ = 12*ρ*(τ*(q*m)) := by ring
    _ ≤ 12*ρ*(τ*(B^2*K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left step hu.le) (by positivity)
    _ = 12*B^2*ρ*(τ*K) := by ring
    _ ≤ 12*B^2*ρ*(6*P) := mul_le_mul_of_nonneg_left drop (by positivity)
    _ = _ := by ring

#print axioms slack
#print axioms propagate
#print axioms join_positive
#print axioms height
#print axioms height_distance
#print axioms shift
#print axioms target
#print axioms cancel
end
end Periodic.ScaleJoin
