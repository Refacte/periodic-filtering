import LagFlux
namespace Periodic.LagGuard
noncomputable section
open LagFlux
set_option maxHeartbeats 1800000

theorem tilt : let L : ℝ := 9/4
               let s : ℝ := 1/L
               0.24-0.24^2/2 > (1-s)^2/2 ∧
               0.98*0.74*(1-L*0.26) > (L*0.76-1)*(1-(s+0.74)/2) ∧
               0.26^2/(2-0.26-s) < 0.053 ∧
               0.98*(0.74-0.053/2)*(1-L*0.313)/(0.76-0.313) >
                 0.26*(5/4:ℝ)/0.74 := by
  norm_num

variable {n : ℕ} (g : Data n)
theorem decay (h : ℕ) (hh : h ≤ n)
    (zero : ∀ j, h ≤ j → j ≤ n+1 → g.u j = g.d j)
    (barrier : ∀ j, h ≤ j → j ≤ n → g.v j * g.A j < 0 →
      5/4 * |g.v j| < |g.v (j+1)|)
    (excess : budget g n < g.E h) :
    |g.v h| ≤ (4/5:ℝ)^(n+1-h) * g.W (n+1) := by
  have grow (j : ℕ) (a : h ≤ j) (b : j ≤ n) : |g.v j| ≤ 4/5 * |g.v (j+1)| := by
    have p := cut g j b (zero _ a (by omega)) (zero _ (by omega) (by omega))
    have s := g.mono h j a (by omega)
    have t := barrier j a b (by linarith only [p,s,excess])
    linarith only [t]
  have walk (k : ℕ) (hk : h+k ≤ n+1) :
      |g.v h| ≤ (4/5:ℝ)^k * |g.v (h+k)| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,mul_assoc,← Nat.add_assoc]
      exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left
        (grow (h+k) (by omega) (by omega)) (by positivity))
  have a := walk (n+1-h) (by omega)
  rw [Nat.add_sub_of_le (by omega : h ≤ n+1)] at a
  exact a.trans (mul_le_mul_of_nonneg_left (g.bound _ le_rfl) (by positivity))

theorem screen (h : ℕ) (hh : h ≤ n) (ha : |g.A h| ≤ 1)
    (zero : ∀ j, h ≤ j → j ≤ n+1 → g.u j = g.d j)
    (barrier : ∀ j, h ≤ j → j ≤ n → g.v j * g.A j < 0 →
      5/4 * |g.v j| < |g.v (j+1)|) :
    g.E h ≤ budget g n + (4/5:ℝ)^(n+1-h) * g.W (n+1) := by
  have z := g.bound (n+1) le_rfl
  have p := (abs_nonneg _).trans z
  rcases le_or_gt (g.E h) (budget g n) with l|l
  · exact l.trans (le_add_of_nonneg_right (by positivity))
  have e := cut g h hh (zero _ le_rfl (by omega)) (zero _ (by omega) (by omega))
  have t := decay g h hh zero barrier l
  have u := neg_le_abs (g.v h * g.A h)
  rw [abs_mul] at u
  linarith only [e,t,u,mul_le_mul_of_nonneg_left ha (abs_nonneg (g.v h))]

theorem depth {d u v A B : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hi : 0 < d → u=0 ∧ v=0)
    (bal : A+B=2*d-u-v) : d = max (A+B) 0 / 2 := by
  rcases hd.eq_or_lt with h|h
  · rw [max_eq_right (by linarith : A+B ≤ 0)]
    linarith
  · obtain ⟨a,b⟩ := hi h
    rw [max_eq_left (by linarith : 0 ≤ A+B)]
    linarith

theorem recover {d l r A B C D : ℝ} (h : d = max (A+B) 0 / 2)
    (ha : |A-C| ≤ 2*l) (hb : |B-D| ≤ 2*r) :
    |d - max (C+D) 0/2| ≤ l+r := by
  obtain ⟨a,b⟩ := abs_le.mp ha
  obtain ⟨c,e⟩ := abs_le.mp hb
  rw [h]
  apply abs_le.mpr
  constructor
  · rcases le_total (C+D) 0 with m|m
    · rw [max_eq_right m]
      linarith [le_max_right (A+B) (0:ℝ)]
    · rw [max_eq_left m]
      linarith [le_max_left (A+B) (0:ℝ)]
  · rcases le_total (A+B) 0 with m|m
    · rw [max_eq_right m]
      linarith [le_max_right (C+D) (0:ℝ)]
    · rw [max_eq_left m]
      linarith [le_max_left (C+D) (0:ℝ)]

theorem inactive {d x y z X Y Z b β : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z)
    (he : b-β = 2*y-x-z) (h : X + 2*Y + Z < b) (hc : d*β = 0) : d = 0 := by
  obtain ⟨a,_⟩ := abs_le.mp hx
  obtain ⟨_,c⟩ := abs_le.mp hy
  obtain ⟨e,_⟩ := abs_le.mp hz
  have hp : 0 < β := by linarith
  exact (mul_eq_zero.mp hc).resolve_right hp.ne'

#print axioms tilt
#print axioms decay
#print axioms screen
#print axioms depth
#print axioms recover
#print axioms inactive
end
end Periodic.LagGuard
