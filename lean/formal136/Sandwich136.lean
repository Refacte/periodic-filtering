import Bank135

namespace Filter136.Sandwich
noncomputable section
open Filter135.Bank
set_option maxHeartbeats 1200000

def gain (k : ℝ) := (k-21)/(k+3)

theorem anchors :
    (1787581622:ℝ)*226*227/(10^8*367*366)-1 < 5.8274 ∧
    (1786771036:ℝ)*226*227/(10^8*368*367)-1 < 5.7872 := by norm_num

theorem side {j : ℝ} (hj : 370 ≤ j)
    (e P : ℕ → ℝ) (p0 : P 0 = 1) (N : ℕ)
    (hp : ∀ n < N, P (n+1) = gain (idx j n)*P n)
    (he : 0.00002765 ≤ e 0) (he' : e 0 < 0.0465)
    (step : ∀ n < N,
      |e (n+1) - gain (idx j n)*e n| ≤ fee/(idx j n)^14) :
    0 < e N ∧ e N < 0.047 * P N := by
  constructor
  · apply reserve j e hj he N
    intro n hn
    have l := (abs_le.mp (step n hn)).1
    unfold gain at l
    linarith only [l]
  · let d := fun n => 0.047 * P n - e n
    suffices h : 0 < d N from sub_pos.mp h
    apply reserve j d hj _ N
    · intro n hn
      have u := (abs_le.mp (step n hn)).2
      change gain (idx j n)*d n - fee/(idx j n)^14 ≤ d (n+1)
      dsimp [d]
      rw [hp n hn]
      linarith only [u]
    · dsimp [d]
      rw [p0]
      linarith

theorem cap {j : ℝ} (hj : 370 ≤ j) (hj' : j ≤ 371)
    (P : ℕ → ℝ) (p0 : P 0 = 1) (N : ℕ)
    (hp : ∀ n < N, P (n+1) = gain (idx j n)*P n) :
    0 < P N ∧ P N * (idx j N + 1) ≤ 372 := by
  induction N with
  | zero => simp [idx,p0]; linarith
  | succ n ih =>
    obtain ⟨pos,b⟩ := ih (fun i h => hp i (by omega))
    have hjn : 370 ≤ idx j n := by
      unfold idx
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    have t : idx j (n+1)+1 = idx j n + 3 := by unfold idx; push_cast; ring
    rw [hp n (by omega),t]
    unfold gain
    constructor
    · exact mul_pos (div_pos (by linarith) (by linarith)) pos
    · rw [mul_right_comm, div_mul_cancel₀ _ (by linarith : idx j n + 3 ≠ 0)]
      nlinarith

theorem sandwich {j : ℝ} (hj : 370 ≤ j) (hj' : j ≤ 371)
    (z w P : ℕ → ℝ) (p0 : P 0 = 1) (N : ℕ)
    (hp : ∀ n < N, P (n+1) = gain (idx j n)*P n)
    (hz : 5.78092765 ≤ z 0) (hz' : z 0 < 5.8274) (hw : w 0 = 5.7809)
    (step : ∀ n < N,
      |(z (n+1) - gain (idx j n)*z n) - (w (n+1) - gain (idx j n)*w n)|
        ≤ fee/(idx j n)^14) :
    w N < z N ∧ z N - w N < 0.047 * P N ∧
      (z N - w N)*(idx j N+1) < 18 := by
  have q := side hj (fun n => z n - w n) P p0 N hp
    (by linarith) (by linarith) (by
      intro n hn
      rw [show z (n+1)-w (n+1)-gain (idx j n)*(z n-w n) =
        (z (n+1)-gain (idx j n)*z n)-(w (n+1)-gain (idx j n)*w n) by ring]
      exact step n hn)
  have b := (cap hj hj' P p0 N hp).2
  have r : 0 < idx j N + 1 := by unfold idx; positivity
  exact ⟨sub_pos.mp q.1,q.2,by linarith only [b,mul_lt_mul_of_pos_right q.2 r]⟩

theorem forecast {k z w : ℝ} (hk : 370 ≤ k)
    (he : (z-w)*(k+3) < 18) (hz : 576/k < z) : 558/k < w := by
  have p : 0 < k := by linarith
  have h : z-w < 18/(k+3) := (lt_div_iff₀ (by linarith : 0 < k+3)).mpr he
  have h' : (18:ℝ)/(k+3) < 18/k := by field_simp; linarith
  have eq : (558:ℝ)/k + 18/k = 576/k := by ring
  linarith

theorem delta {k v u : ℝ} (hk : 370 ≤ k)
    (h : (11540/k^2 - 1/k^2)/1.000001 ≤ v) (e : |u-v| ≤ 1/k^2) :
    11000/k^2 < u := by
  have pp : 0 < k := by linarith
  have t : (11000:ℝ)/k^2 + 1/k^2 < (11540/k^2 - 1/k^2)/1.000001 := by
    field_simp
    norm_num
  linarith only [h,t,(abs_le.mp e).1]

#print axioms anchors
#print axioms side
#print axioms cap
#print axioms sandwich
#print axioms forecast
#print axioms delta
end
end Filter136.Sandwich
