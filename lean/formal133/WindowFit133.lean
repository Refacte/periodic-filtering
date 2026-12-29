import Tangent133
import Mathlib.Data.Nat.Log

namespace Filter133.Tangent

open Filter Topology
noncomputable section

theorem logarithmic_size {j : ℝ} (hj : 0 < j) (m : ℕ)
    (hm : j ≤ (2:ℝ)^m) : startingError (4*m) ≤ eta j := by
  have hh : (24/1000:ℝ)^4 ≤ ((1:ℝ)/2)^20 := by norm_num
  have hh' := pow_le_pow_left₀ (by norm_num) hh m
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 20, pow_mul ((1:ℝ)/2)] at hh'
  have hz : ((1:ℝ)/2)^m ≤ 1/j := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le hj hm
  have ha := hh'.trans (pow_le_pow_left₀ (by positivity) hz 20)
  unfold startingError eta
  rw [show 36 / j = 36*(1/j) by ring,mul_pow,←mul_assoc]
  exact mul_le_mul (by norm_num) ha (by positivity) (by positivity)

theorem logarithmic_fit (n : ℕ) :
    ∃ w : ℕ, w ≤ n+32 ∧ w ≤ 4*Nat.clog 2 (n+2482) ∧
      startingError w ≤ eta ((n : ℝ)+2482) := by
  obtain ⟨w, hw, h⟩ := window_exists n
  refine ⟨min w (4*Nat.clog 2 (n+2482)), (min_le_left _ _).trans hw, min_le_right _ _, ?_⟩
  rcases le_total w (4*Nat.clog 2 (n+2482)) with h' | h'
  · rwa [min_eq_left h']
  rw [min_eq_right h']
  apply logarithmic_size (by positivity)
  exact_mod_cast Nat.le_pow_clog (b:=2) (by decide) (n+2482)

#print axioms logarithmic_size
#print axioms logarithmic_fit

structure Transfer where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Good (T : Transfer) : Prop :=
    1 ≤ T.a ∧ |T.b| ≤ (722/1000)/2450 ∧ |T.c| ≤ 35/10000 ∧ |T.d| ≤ 23/1000

def CloseAt (T U : Transfer) (j : ℝ) : Prop :=
    |T.a-U.a|+|T.b-U.b| ≤ 31*eta j ∧ |T.c-U.c|+|T.d-U.d| ≤ 31*eta j

def step (T : Transfer) (z : ℝ) : ℝ := project T.a T.b T.c T.d z

def path (T : ℕ → Transfer) (z : ℝ) : ℕ → ℝ
  | 0 => z
  | t+1 => step (T t) (path T z t)

theorem path_cone {T : ℕ → Transfer} {w : ℕ} {z : ℝ}
    (ht : ∀ k < w, Good (T k)) (hz : |z| ≤ 16/1000) :
    |path T z w| ≤ 16/1000 := by
  induction w with
  | zero => exact hz
  | succ w ih =>
    obtain ⟨ha,hb,hc,hd⟩ := ht w w.lt_succ_self
    have hw := ih (fun k hk => ht k (Nat.lt_succ_of_lt hk))
    exact (projection_cone ha hb hc hd hw).2.le.trans (by norm_num)

theorem path_error {T U : ℕ → Transfer} {w : ℕ} {z i : ℝ}
    (hi : 2450 ≤ i) (hz : |z| ≤ 16/1000)
    (ht : ∀ k < w, Good (T k)) (hu : ∀ k < w, Good (U k))
    (hd : ∀ k < w, CloseAt (T k) (U k) (i+(k:ℝ)))
    (hw : startingError w ≤ eta (i+(w : ℝ))) :
    |path T z w-path U 0 w| ≤ 71*eta (i+(w : ℝ)) := by
  apply window_error hi (fun k => |path T z k - path U 0 k|) w _ _ hw
  · simpa [path] using hz
  intro t h
  have ht' := path_cone (w:=t) (T:=T) (fun k hk => ht k (Nat.lt_trans hk h)) hz
  have hu' := path_cone (w:=t) (T:=U) (fun k hk => hu k (Nat.lt_trans hk h))
    (show |(0:ℝ)| ≤ 16/1000 by norm_num)
  obtain ⟨a,b,c,d⟩ := ht t h
  obtain ⟨A,B,C,D⟩ := hu t h
  have hv := projection_cone a b c d ht'
  have hV := projection_cone A B C D hu'
  exact project_step hv.1 ((show (0:ℝ) < 99994/100000 by norm_num).trans hV.1)
    c d hu' (hV.2.le.trans (by norm_num)) (hd t h).1 (hd t h).2

#print axioms path_cone
#print axioms path_error

-- A window stores the two sequences of transfer coefficients and
-- the terminal tangent information. The polynomial path starts at zero.
structure Window where
  T : ℕ → Transfer
  U : ℕ → Transfer
  i : ℝ
  w : ℕ
  z : ℝ
  x : ℝ
  y : ℝ
  X : ℝ
  Y : ℝ
  s : ℝ
  a : ℝ
  g : ℝ

def ratio (W : Window) : ℝ := path W.T W.z W.w
def estimate (W : Window) : ℝ := path W.U 0 W.w
def denominator (W : Window) : ℝ := -2*W.s*(W.X+estimate W*W.Y)

def rowError (W : Window) : ℝ :=
  |W.s*W.a-W.s/denominator W| +
  |W.s*W.a*ratio W-W.s*estimate W/denominator W|

structure Valid (W : Window) (j : ℝ) : Prop where
  start : 2450 ≤ W.i
  stop : W.i + (W.w:ℝ) = j
  initial : |W.z| ≤ 16/1000
  trueGood : ∀ k < W.w, Good (W.T k)
  approxGood : ∀ k < W.w, Good (W.U k)
  close : ∀ k < W.w, CloseAt (W.T k) (W.U k) (W.i+(k:ℝ))
  fits : startingError W.w ≤ eta j
  sign : |W.s| = 1
  tangent : -2*W.s*(W.x+ratio W*W.y) = 1/W.a
  dx : |W.x-W.X| ≤ 3*eta j
  dy : |W.y-W.Y| ≤ 3*eta j
  fast : |W.Y| ≤ 7/1000
  scale : 0 < W.g
  cube : W.g^2 = j^3
  amplitude : 0 < W.a
  growth : W.a ≤ 7/10*W.g

theorem row_composition {W : Window} {j : ℝ} (hj : 2482 ≤ j)
    (H : Valid W j) :
    0 < denominator W ∧ rowError W < 5*j^3*eta j := by
  have he := eta_pos (show 0 < j by linarith)
  have h1 : |ratio W| ≤ 16/1000 := path_cone H.trueGood H.initial
  have h2 : |estimate W| ≤ 16/1000 :=
    path_cone H.approxGood (by norm_num)
  have h3 : |ratio W - estimate W| ≤ 71*eta j := by
    have h := path_error H.start H.initial H.trueGood H.approxGood H.close
      (by rw [H.stop]; exact H.fits)
    rwa [H.stop] at h
  have h4 : |denominator W - 1/W.a| < 8*eta j :=
    tangent_difference he H.sign H.tangent H.dx H.dy H.fast h1 h3
  have h := window_row hj H.scale H.cube H.amplitude H.growth h4 h2 h3
  have hx : W.s*W.a-W.s/denominator W = W.s*(W.a-1/denominator W) := by ring
  have hy : W.s*W.a*ratio W-W.s*estimate W/denominator W =
      W.s*(W.a*ratio W-estimate W/denominator W) := by ring
  unfold rowError
  rw [hx,hy,abs_mul,abs_mul W.s,H.sign,one_mul,one_mul]
  exact h

theorem row_composition_sum (W : ℕ → Window)
    (H : ∀ n, Valid (W n) ((n:ℝ)+2482)) :
    Summable (fun n => rowError (W n)) ∧
    ∑' n, rowError (W n) < 61/10^42 := by
  apply total_row_bound
  · intro n
    unfold rowError
    positivity
  intro n
  have h : 0 ≤ (n:ℝ) := by positivity
  exact (row_composition (by linarith) (H n)).2.le

#print axioms row_composition
#print axioms row_composition_sum

end
end Filter133.Tangent
